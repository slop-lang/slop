# SLOP Language Specification

**Symbolic LLM-Optimized Programming**

Version 0.4.0

## 1. Design Philosophy

SLOP is designed for hybrid generation where:
- Humans specify intent via contracts and types
- Machines generate implementation
- Machines verify correctness
- Machines compile to efficient native code via C

Core principles:
- S-expression syntax eliminates parsing ambiguity
- Range types catch bounds errors: at compile time where the value is known, at run time otherwise (see 6.1, Range Checking)
- Mandatory contracts define correctness
- Explicit holes enable fine-grained LLM generation
- Transpiles to C for maximum portability and performance

## 2. Lexical Structure

```
; Comments start with semicolon
;; Documentation comments use double semicolon

; Atoms
identifier  = [a-z_$@][a-zA-Z0-9_\-/*<>=!?.]*   ; $result, @intent, snake_case, kebab-case
operator    = [+\-*/!<>=&|^%?]+                 ; +  ->  <=  !=  ...
type-name   = [A-Z][a-zA-Z0-9_]*                 ; also UPPER_SNAKE constants: MAX_CONN
keyword     = :[a-z][a-z0-9-]*                   ; :arena  :c-name  :complexity
number      = -?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?   ; 42  -7  3.14  1.5e-3  2E10
string      = "([^"\\]|\\.)*"                  ; escapes: \n \t \r \" \\
symbol      = '[a-zA-Z_][a-zA-Z0-9_-]*            ; 'red  'Fizz
range       = ..                                 ; (Int 0 .. 9); (Int 0..9) also reads as a range

; A number must be followed by whitespace, a delimiter or `..`: 3.14f, 1e and
; 0x1F are parse errors. There are no hex, octal or suffixed literals.

; Delimiters
(  )        ; S-expression bounds
```

## 3. Grammar

```
program     = form*
form        = '(' keyword args ')'
args        = (form | atom | literal)*
atom        = identifier | type-name | symbol
literal     = number | string | 'true | 'false | 'nil | 'none | 'unit
```

### 3.1 Top-Level Forms

```
(module name exports? form*)
(export name*)
(import module-name name*)
(type name type-expr)
(const name Type const-expr)
(fn name params body)
```

### 3.2 Constants

```
(const name Type const-expr)

; const-expr: literals, other constants, arithmetic/bitwise on constants, sizeof
; NOT allowed: function calls, variable references, runtime expressions

(const MAX_CONN Int 128)
(const BUF_SIZE U64 (* 4 1024))
(const FLAGS Int (| FLAG_A FLAG_B))
```

**C Mapping:** Integers → `#define`, others → `static const`.

### 3.3 Type Expressions

```
; Primitives with ranges
(Int)                    ; Any integer (int64_t)
(Int min ..)             ; Integer >= min
(Int .. max)             ; Integer <= max
(Int min .. max)         ; Integer in range [min, max]

(I8) (I16) (I32) (I64)   ; Explicit width signed
(U8) (U16) (U32) (U64)   ; Explicit width unsigned

(Float)                  ; 64-bit float (double)
(F32)                    ; 32-bit float
(F64)                    ; 64-bit float, explicit-width spelling of Float

(Bool)                   ; true or false (uint8_t)

(String)                 ; Record: { data: (Ptr U8), len: U64 }
(String .. max-len)      ; String with max length      (not enforced yet)
(String min .. max)      ; String with length in range (not enforced yet)

(Bytes)                  ; Record: { data: (Ptr U8), len: U64, cap: U64 }
(Bytes .. max-len)       ; Bounded byte buffer         (not enforced yet)

; Collections
(List T)                 ; Dynamic array of T
(List T n)               ; Fixed-size array of exactly n elements
(List T min ..)          ; List with at least min elements (not enforced yet)
(List T min .. max)      ; List with length in range     (not enforced yet)

(Array T n)              ; Fixed-size array (stack allocated)

(Map K V)                ; Hash map from K to V
(Set T)                  ; Hash set of T

; Algebraic types
(enum val1 val2 ...)           ; Enumeration (C enum)
(union (tag1 T1) (tag2 T2))    ; Tagged union (single payload per variant)
(union (tag T1 T2 ...))        ; Tagged union (multi-field payload)
(record (field1 T1) (field2 T2))  ; Struct

; Recursive unions: variants must not embed the parent union by value,
; as this creates an infinite-size C struct. Use (Ptr T) or (List T) instead.
;   (bad-node MyUnion)            ; ERROR — infinite size
;   (bad-maybe (Option MyUnion))  ; ERROR — Option embeds T by value
;   (ok-children (List MyUnion))  ; OK — List is a fixed-size struct (pointer to data)
;   (ok-next (Ptr MyUnion))       ; OK — pointer is fixed size

; Pointers (explicit when needed)
(Ptr T)                  ; Pointer to T (may be nil)
(ScopedPtr T)            ; Scoped pointer (freed when scope ends)

; Function types
(Fn (T1 T2) -> R)        ; Function pointer
(Fn (T1 T2) R)           ; The same type, without the arrow
(Fn R)                   ; Shorthand for (Fn () -> R)

; Utility types
(Option T)               ; T or none - sugar for (union (some T) (none))
(Result T E)             ; Success or error - sugar for (union (ok T) (error E))

; Concurrency types (requires thread library)
(Chan T)                 ; Typed channel for inter-thread communication
(Thread T)               ; Thread handle with result type T

; Type aliases
(type Name Type)         ; e.g. (type UserId (Int 1 ..)), (type Handler (Fn (Request) -> Response))
```

(`(Slice T)`, `(OptPtr T)` and an `(alias ...)` form are planned but not
implemented; see section 10.)

The three `Fn` spellings name one type and can be mixed freely. The arrow form
matches `@spec` and is the one this document uses; the standard library is
written without the arrow.

A `(type Name (Map K V))`, `(Set T)`, `(List T)` or `(Option T)` names that
container. A value of the container type can be passed where the alias is
expected, and the other way round, when the element types agree.

### 3.3.1 Type Invariants

Types can declare invariants that must hold for all values:

```lisp
(type Graph (record (triples (List Triple)) (size GraphSize))
  (@invariant (== size (list-len triples))))
```

**Semantics:**
- Invariant expressions use field names directly (not prefixed)
- Verifier automatically assumes invariant holds for function parameters of that type
- Constructors should maintain the invariant (not automatically checked)

**Use cases:**
- Cached computed values (size == list-len)
- Relational constraints between fields
- Domain-specific validity conditions

### 3.4 Function Definitions

```
(fn name ((param1 Type1) (param2 Type2) ...)
  annotations*
  body)

; Parameter modes
(fn name ((param Type)         ; Read-only (default; `in` says so explicitly)
          (mut param Type)     ; A mutable local copy of a value type
          (param (Ptr T)))     ; Change the caller's value: pass (addr x)
  ...)

; Memory context (explicit when needed)
(fn name ((arena Arena) (param Type) ...)
  ...)  ; Allocations use arena

; C name override for external interop
(fn slop-parse-int ((s (Ptr Char)))
  (@intent "Parse integer")
  (@spec (((Ptr Char)) -> Int))
  body
  :c-name "parse_int")  ; Emits as parse_int() in C
```

#### Parameters and mutability

Every parameter is passed by value. What a function may do with one depends on
its mode, and both `slop check` and `slop build` enforce it:

- **Unmarked (or `in`)**: the parameter's own value is read-only. Reassigning it
  (`(set! p v)`), changing a field of it (`(set! p f v)`, `(set! (. p f) v)`),
  and `list-push` / `list-pop` on it or on a List field of it are errors: each
  would change only the function's copy, and the change would be lost.
  Storage the value merely points to stays writable: the contents of a Map or
  Set (they are handles), a List's elements through `list-set`, and anything
  reached through a pointer, `deref` or `@`.
- **`mut`**: the parameter is a mutable local copy. The function may reassign
  it and change its fields -- for example push onto a copy of a record's list
  and return the record -- but the caller never sees the change. `mut` is for
  value types (scalars, records, unions, Option, Result, Ptr); on a List, Map
  or Set it is an error, because a copy of one shares the caller's storage.
  A closure captures a `mut` parameter by reference, like a `mut` local.
- **Changing the caller's value**: take a `(Ptr T)` and have the caller pass
  `(addr x)`; write through it with `deref` or a field access.

```
(fn with-item ((arena Arena) (mut b Bag) (x Int))   ; functional update of a copy
  (@spec ((Arena Bag Int) -> Bag))
  (list-push (. b items) x)
  b)

(fn push-to ((arena Arena) (xs (Ptr (List Int))) (x Int))   ; changes the caller's list
  (@spec ((Arena (Ptr (List Int)) Int) -> Unit))
  (list-push (deref xs) x))
; caller: (push-to arena (addr ys) 4)
```

`out` is not a mode (use a `(Ptr T)` parameter), and neither is any other word
in the first position of a three-element parameter form.

The `:c-name` attribute allows specifying a clean C name for external code to call.
The transpiler emits both the clean name and a #define alias for the SLOP-prefixed name.
Without it a function's C name is qualified by its module and package (see 6.3).

### 3.5 Annotations

```
; Required annotations
(@intent "Human-readable description")
(@spec ((ParamTypes...) -> ReturnType))

; Optional annotations (prefix or infix notation)
(@pre boolean-expr)              ; Precondition
(@post boolean-expr)             ; Postcondition ($result for return value)
(@assume boolean-expr)           ; Trusted axiom for verification (e.g., FFI behavior)
(@invariant boolean-expr)        ; Type invariant (on type definitions only)
(@loop-invariant boolean-expr)   ; Loop invariant (first form(s) of a for-each/while/for body; checked)
(@callback-assume param expr)    ; Property of callback args ($callback-arg for each arg)

; Infix notation (contracts only) - curly braces denote infix expressions
(@pre {x > 0})                   ; Equivalent to (@pre (> x 0))
(@pre {x >= 0 and x <= 100})     ; Equivalent to (@pre (and (>= x 0) (<= x 100)))
(@post {$result == a + b})       ; Equivalent to (@post (== $result (+ a b)))
; Precedence: *, /, % > +, - > comparisons > and > or
; Use () for grouping: {(a + b) * c}
; Use prefix for function calls: {(len arr) > 0}
(@example (args...) -> result)   ; Example for testing
(@example :eq eq-fn (args...) -> result)  ; Use custom equality function
; Arguments and the expected result are ordinary expressions, not just literals:
; a call to another function in the module or one of its imports is allowed.
;   (@example ((make-node arena) "href") -> (some "http://example.com"))
; `_` in the expected result means "do not compare this position".
; :eq eq-fn compares the result with the expected value, (eq-fn result expected);
; for a List result it compares them element by element instead. Without :eq, a
; record, union, Option or Result result is compared structurally, so its
; expected value must be written as a constructor: (record-new R (f v) ...),
; (R v ...), a variant, (some ...), (none), (ok ...) or (error ...). Any other
; expected value for such a result is reported as unrunnable.
(@property (forall (x T) expr))  ; Property that should hold
(@deprecated "message")          ; Mark as deprecated with migration hint
(@doc "Extended documentation")  ; Detailed docs, emits as C comment

; Memory annotations
(@alloc arena)                   ; Function allocates in arena
(@alloc static)                  ; Function returns static/global data
(@alloc none)                    ; Function does not allocate
(@pure)                          ; No side effects, deterministic

; Generic type parameters
(@generic (T))                   ; Declare type parameter for polymorphic function
(@generic (T U))                 ; Multiple type parameters
; Type variables appear in @spec param/return types. At call sites, the checker
; unifies argument types to bind type variables and substitutes into the return type.
; The fn form params use concrete types for C codegen.

; Hybrid generation annotations
(@generation-mode deterministic)
(@generation-mode template name)
(@generation-mode llm)
(@derived-from "source-path")
(@generated-by source :version v :timestamp t)

; Dependency annotations (for scaffolded/generated code)
(@requires category
  :prompt "Question"              ; Optional - triggers user prompt
  :options ((desc sym)...)        ; Optional - choices for user
  (fn-sig ...)                    ; Required function signatures
  ...)
```

### 3.6 Expressions

```
; Literals
42                       ; Integer
3.14  1.5e-3  1e10       ; Float (a dot or an exponent; a suffix such as 3.14f is a parse error)
"hello"                  ; String
'symbol                  ; Symbol (enum value)
true false nil           ; Boolean and nil
none unit                ; The empty Option, and the Unit value
; A literal is reserved: no variable, parameter, constant, function or type
; can take its name, since every read of the name is the literal

; Variables and binding
identifier               ; Variable reference
(let ((name expr)...) body)           ; Immutable bindings (set! disallowed; pushing onto its own list is fine)
(let ((mut name expr)...) body)       ; Mutable bindings (set! allowed)
(let ((mut name Type expr)...) body)  ; Mutable with explicit type
(let* ((name expr)...) body)          ; Sequential bindings -- currently broken (#314);
                                      ; let already binds in order
; Names bound by for, for-each, match and with-arena are immutable too;
; copy one into (let ((mut name ...))) to change it. Constants cannot be set!.
; A for-each or match binding is a copy of the element or payload, so
; list-push/list-pop on it, or on a List field of it, is an error: the change
; would be lost. Grow a (let ((mut ...))) copy and write it back, or hold the
; element as a (Ptr T) and push through it.

; Control flow
(if cond then else)                   ; else is optional; more operands is an error
(cond (test1 expr1) (test2 expr2) ... (else default))   ; a cond whose value is used
                                      ; and has no else aborts when no test holds
(match expr ((pattern1) body1) ((pattern2) body2) ...)
(while cond body)
(for (i start end) body)
(for-each (item collection) body)     ; Iterate List, Set (keys), or Map (keys)
(for-each ((key value) map) body)     ; Iterate Map key-value pairs
(do expr1 expr2 ...)         ; Sequence, returns last

; for-each Collection Types:
; - List: iterates elements in order
; - Set: iterates elements (zero allocation, order unspecified)
; - Map with (var map): iterates keys only (zero allocation, order unspecified)
; - Map with ((k v) map): iterates key-value pairs (zero allocation, order unspecified)
;
; Map and Set order -- for-each, map-keys and set-elements alike -- is
; deterministic: the same sequence of operations on the same keys gives the
; same order on every run and platform, (Ptr T) keys included. It is otherwise
; unspecified and may change between releases; sort when order matters.
; Changing a Map or Set inside a for-each over it is undefined: the loop may
; skip or repeat entries (it never reads outside the collection).
(break)                          ; Leave the innermost loop
(continue)                       ; Next iteration of the innermost loop
(return expr)

; Functions
(fn ((param Type)...) body)      ; Lambda (see Captures below)
(name arg1 arg2...)              ; Application

; Data construction
(list Type e1 e2...)                     ; Dynamic list (Type required)
(set Type e1 e2...)                      ; Set literal (Type required)
(record-new Type (f1 v1) (f2 v2)...)     ; Struct construction (named fields)
(TypeName v1 v2 ...)                     ; Struct construction (positional)
(union-new Type Tag v1 v2 ...)           ; Tagged union construction
(Type (Tag v1 v2 ...))                   ; Tagged union construction by type name
(Type Tag)                               ; ... for a variant with no payload
; Every payload must be given and the tag must be a variant of Type.
; (Type Tag v), without the inner parens, is an error, and so is a bare
; (Tag v): use one of the forms above. Option and Result are built with
; (some v) / none and (ok v) / (error e).

; Collection literals carry their element type explicitly:
;   (list Int 1 2 3)              → (List Int)
;   (set Int 1 2 3)               → (Set Int)
;
; The type is not optional and is not inferred from context. There is no map
; literal -- build one with map-new and map-put.
;
; Inside a function, a list or set literal is built in an arena, freshly on
; every evaluation, so it can be returned, stored or mutated; it records that
; arena, and pushes and puts grow it there. A trailing :arena a names it:
; (list Int 1 2 3 :arena a). Otherwise it is the arena in scope (see "The
; arena in scope" below). With no arena in scope it is a transpiler error:
; "list: no arena in scope". A module-level
; (const NAME (List T) (list T ...)) needs no arena: its elements must be
; literals (numbers, strings, true/false), and the list has static storage
; and no arena, so a push onto a copy of it that has to grow it aborts.

; Data access
(. expr field)                   ; Field access (see semantics below)
(@ expr index)                   ; Index access: expr[index]
(set! var value)                 ; Variable mutation (requires mut binding)
(set! expr field value)          ; Field mutation (modifies in place)
(deref ptr)                      ; Dereference pointer: (Ptr T) -> T
(addr expr)                      ; Address-of: T -> (Ptr T)

; Field Access Semantics:
; The transpiler automatically selects -> vs . based on pointer tracking:
;   (. value-var field)   → value_var.field   (struct value)
;   (. pointer-var field) → pointer_var->field (pointer to struct)
;
; Pointer types are detected from:
;   - Function parameters declared as (Ptr T)
;   - Variables assigned from arena-alloc

; Arithmetic
(+ a b) (- a b) (* a b) (/ a b) (% a b)
(& a b) (| a b) (^ a b) (<< a n) (>> a n)
(bit-not a)                      ; Bitwise NOT; there is no ~ operator
(min a b ...) (max a b ...)      ; Minimum/maximum of two or more values

; min and max take two or more operands. (min a b c) is (min (min a b) c).
;   Each operand is evaluated once, in the order written.

; + - * / % take numeric operands, and the checker rejects anything else:
;   Integers of any width (Int, I8..I64, U8..U64, a range type, an alias of
;   one) mix freely, as in C, and give Int.
;   A Float, F32 or F64 operand makes the result floating: F64 if any operand
;   is F64, else F32 if any is F32, else Float. (* x 2.0) with x an F32 is F32.
;   % is integer-only.
;   There is no pointer arithmetic. Step a pointer through Int:
;     (cast (Ptr U8) (+ (cast Int p) n))
;   Bool, Char, enums, records and String are not numbers. Cast an enum to
;   Int if its ordinal is what you mean; use U8, not Char, for byte values.

; Comparison  
(== a b) (!= a b) (< a b) (<= a b) (> a b) (>= a b)   ; exactly two operands; chain with (and ...)

; == and != are structural on aggregates:
;   String            compared by contents, not by pointer
;   (record ...)      field by field, recursing into nested records and unions
;   (union ...)       tag first, then every payload of the matching variant
;   scalars, (Ptr T)  the C == you would expect; a pointer compares by identity
;
; Two caveats:
;   - A container field -- (List T), (Map K V), (Set T), (Option T), (Result T E)
;     -- inside a record is compared by identity, not contents. The transpiler
;     warns and names the field. Two lists holding equal elements are NOT equal.
;   - == on a container itself is a transpiler error. Match on the variants or
;     compare the fields you mean. So is a union variant whose payload is a
;     container: there is no structural answer for it, and the transpiler says
;     so rather than emitting a comparison that cannot work.

; Boolean
(and a b) (or a b) (not a)

; Type casting
(cast Type expr)                 ; Cast expr to Type

; Memory
(arena-new size)                 ; Create arena
(arena-alloc arena size)         ; Allocate in arena
(arena-free arena)               ; Free entire arena
(with-arena size body)           ; Scoped arena (binds 'arena')
(with-arena :as name size body)  ; Named scoped arena (binds 'name')

; Error handling
(ok value)
(error reason)
(? expr)                         ; Early return on error
```

(`(array ...)` literals, `(put expr field value)` and `(try expr (catch ...))`
are planned but not implemented; see section 10.)

**Captures.** A lambda that uses variables of the scope it is written in
captures them. An immutable binding is captured **by value**: the lambda
gets a copy, made where the lambda is created. A `mut` local or `mut`
parameter is captured **by reference**: the lambda reads and writes the
variable itself, so the outer scope sees its `set!`s. A by-reference
capture is valid only while the variable's scope is live; a lambda that
runs later reads a dead, possibly reused, stack slot.

A lambda passed to `spawn`, `spawn-closure` or `spawn-with-chan` runs on
another thread, typically after the scope that made it has moved on, so it
must not capture a `mut` variable: that is a compile error. Bind an
immutable copy for the thread and capture that:

```lisp
(let ((share part))                  ; part is mut; share is a copy
  (spawn arena (fn () (work share))))
```

### 3.7 Holes (Hybrid Generation)

Holes support two modes: **generation** (create new code) and **refactoring** (improve existing code).

```
;; Generation mode - no existing code
(hole Type "prompt")

(hole Type "prompt"
  :constraints (expr...)
  :examples ((input...) -> output)...
  :context (identifier...)      ; Whitelist of available identifiers
  :required (identifier...)     ; Identifiers that must appear in output
  :complexity tier)

;; Refactoring mode - existing code provided
(hole Type "prompt"
  existing-code-expression
  :complexity tier)
```

**Refactoring Example:**
```lisp
;; Wrap existing code in a hole to request improvements
(hole Bool "simplify this nested conditional"
  (if (> x 0)
    (if (> y 0)
      (do-thing)
      (do-other))
    (do-default))
  :complexity tier-2)

;; The hole-filler will refactor to something like:
(cond
  ((and (> x 0) (> y 0)) (do-thing))
  ((> x 0) (do-other))
  (else (do-default)))
```

When existing code is present, the hole-filler:
1. Preserves the original semantics
2. Applies the improvement described in the prompt
3. Returns refactored code with the same type

**Complexity Tiers:**
```
; tier-1: 1-3B models (trivial expressions)
; tier-2: 7-8B models (simple conditionals)
; tier-3: 13-34B models (loops, multiple conditions)
; tier-4: 70B+ models (algorithms, complex logic)
```

### 3.8 Requirements (Scaffold Dependencies)

The `@requires` annotation declares external dependencies that must be provided
before code can be filled or compiled. This is used by code generators (like
`slop derive`) to mark incomplete scaffolds.

```
; Basic form - just documents dependencies
(@requires category
  (fn-name ((param Type)...) -> ReturnType)
  ...)

; Interactive form - prompts user for implementation choice
(@requires category
  :prompt "Which approach do you want?"
  :options (("Description one" symbol1)
            ("Description two" symbol2))
  (fn-name ((param Type)...) -> ReturnType)
  ...)
```

**Example: Storage requirements for a generated API**

```lisp
(@requires storage
  :prompt "Which storage approach for the Pet API?"
  :options (
    ("In-memory Map - good for prototypes" map)
    ("Database via FFI - I'll provide db-* functions" db)
    ("Custom implementation - I'll implement myself" custom))
  ;; Required function signatures
  (state-get-pet ((state (Ptr PetState)) (id PetId)) -> (Option (Ptr Pet)))
  (state-insert-pet ((state (Ptr PetState)) (pet (Ptr NewPet))) -> Pet)
  (state-delete-pet ((state (Ptr PetState)) (id PetId)) -> Bool))
```

**Behavior:**

1. **LLM/Claude Code**: When `:prompt` is present, the LLM should ask the user
   which option they prefer and generate appropriate code based on choice
2. **`slop fill`**: Warns if unresolved `@requires` exist and suggests resolution
3. **Type checker**: Can verify that `:context` and `:required` in holes reference
   functions declared in `@requires`

### 3.9 Patterns

```
_                            ; Wildcard
identifier                   ; Binding (captures matched value)
'identifier                  ; Quoted value (enum variant match)
literal                      ; Literal match (number, string)
else                         ; Same as _
(Tag p)                      ; Union variant, binding its payload
(Tag p1 p2 ...)              ; Multi-field variant: one name (or _) per payload
(Tag)                        ; Variant with no payload
(some x) (none) (ok x) (error e)   ; Option and Result
```

A pattern naming more payloads than its variant has, or a variant the
matched type does not have, is an error. Names a pattern binds are copies of
the payload: a `list-push`/`list-pop` on one is an error, because the change
would be lost.

A literal pattern must be of a kind the value it is matched against can be
compared with. A string literal on a number, `Bool`, record, union, list,
`Option` or `Result`, and a number on a `String`, record, union, list,
`Option` or `Result`, is an error, on the scrutinee or in a variant's payload
position; so is `true`/`false` in a payload position of one of those types:
`a string literal pattern cannot match the payload of 'num', which is Int`.
A literal against a pointer, and `true`/`false` as a whole pattern, are not
checked.

(Array, list-rest, record, `(union Tag p)` and guard patterns are planned but
not implemented; see section 10.)

**Enum matching**: Use quoted symbols `'Fizz` for enum value matches. Bare identifiers
are bindings (capture the value), not value matches. An enum variant has no
payload, so a list pattern such as `((Fizz) ...)` is an error, reported as
`... names a variant as 'Fizz, not (Fizz)`.

```lisp
(match result
  ('Fizz (println "Fizz"))     ; Match enum value Fizz
  ('Buzz (println "Buzz"))     ; Match enum value Buzz
  (_ (println "other")))       ; Wildcard
```

**String matching**: String literal patterns compare by value. They work both as
a whole pattern and in a variant's payload position.

```lisp
(match token
  ("U64" 64)
  ("U32" 32)
  (_ 0))                       ; Wildcard

(match tok
  ((word "if") 'keyword)       ; Literal in a payload position
  ((word _) 'identifier)
  ((num _) 'number))
```

**Exhaustiveness**: Match expressions must be exhaustive—all variants of the
matched type must be covered, or a wildcard (`_` or `else`) must be present.
Literal arms over an `Int` or a `String` never cover the type, so such a match
needs a wildcard. A match whose value is used (a `let` initializer, an argument,
a return) that meets a value no arm covers aborts with
`SLOP: non-exhaustive match reached`; it never yields a default.

**Arm order**: A wildcard arm goes last. An arm written after one can never
match. Where the match lowers to an if-chain (literal, quoted enum, `Option`
and `Result` arms, and union arms with a literal in a payload) and is used as
a statement or as a function's value, that arm is an error:
`an arm after a catch-all (_ or else) can never match`. A match on union
variants with no literal in a payload lowers to a switch instead, which
accepts a variant arm after the wildcard; there a second wildcard is the
error, wherever the match is used:
`a second catch-all arm (_ or else) can never match`.

## 4. Module System

```
(module user-service
  (export create find update delete)
  (import strlib (contains starts-with))
  
  (type UserId (Int 1 ..))
  (type User (record
    (id UserId)
    (name (String 1 .. 100))
    (email (String 1 .. 255))
    (status (enum active inactive deleted))))
  
  (fn create ((arena Arena) (name String) (email String))
    (@intent "Create a new user")
    (@spec ((Arena String String) -> (Result (Ptr User) Error)))
    (@alloc arena)
    ...))
```

A module's name is its identity in a build: it becomes the prefix of every C
name it defines and the name of its generated files. Two files that declare
the same module name in one build are an error that names both files. When
two search paths each hold a file for an imported module name, the first in
search order is used; if an import then fails against it, the error also
names the file it shadowed.

### 4.1 Name Resolution

Imports are per name and per module. An unqualified call `(n ...)` in module `M`
resolves, in order, to:

1. a local binding named `n`;
2. `M`'s own function or FFI declaration `n`;
3. the function `n` that `M` imports, via `(import X (n))`;
4. a builtin.

Other modules in the same build are not consulted. A function that `M` neither
defines nor imports cannot be called from `M`, even if another module in the
build defines it. Two modules may export functions with the same name. What
`M` calls is decided by what `M` imports, never by build order.

These are errors:

```
(module m
  (import alpha (f))
  (import beta (f))      ; error: 'f' is imported from both 'alpha' and 'beta'
  ...)

(module m
  (import beta (f))
  (fn f ((x Int)) ...)   ; error: 'f' is defined in module 'm' and also imported from 'beta'
  ...)
```

Type names resolve the same way. A type name `T` written in module `M` is, in
order:

1. `M`'s own type `T`;
2. the type `T` that `M` imports, via `(import X (T))`;
3. a builtin type.

A type name that `M` neither defines nor imports is an error, even if another
module defines it: `type 'Pt' is defined in module 'alpha' but not imported`.
Two modules may define types of the same name. `alpha`'s `Pt` and `beta`'s
`Pt` are different types with their own fields, and passing one where the
other is expected is a type error. The two import errors above apply to types
too. A value can still have a type that `M` never names, such as the result of
an imported function, and using it needs no import. If `M` does name such a
type without importing it, the build accepts the name only when exactly one
module defines it. Otherwise it reports `type 'Scores' is defined in modules
'delta' and 'epsilon' - import it from the one you mean`.

Type aliases, including aliases of `Result`, `Option`, `Map` and `Set`, are
type names and resolve by the same rules.

Enum and union variants follow the type they belong to. A variant `v` in `M`
is, in order:

1. a variant of a type `M` defines;
2. a variant of a type `M` imports;
3. a builtin variant (`some`, `none`, `ok`, `error`).

A `match` arm names a variant of the scrutinee's type, whatever else `M`
defines or imports.

```
(module m
  (import hue (Color))   ; Color has red
  (import tint (Paint))  ; Paint has red
  (fn f () ... 'red ...)) ; error: variant 'red' is ambiguous: imported from both 'tint' (Paint) and 'hue' (Color)
```

A variant of a type `M` neither defines nor imports takes the type that is
expected where it appears, if that type has it: an argument's parameter type,
a record field's type, a typed `let` binding, or the function's return type.
So `(paint-code 'red)` is `Paint`'s `red` even if `M` imports neither `Paint`
nor another type with a `red`. Otherwise it is accepted only if exactly one
type in the build has a variant of that name. It never takes the place of a
function of the same name that `M` defines or imports. When
several types have it, the build reports `variant 'red' belongs to types in
modules 'tint' (Paint) and 'hue' (Color) - import the type you mean`.

Inside a function, a call to the function's own name is recursion unless the
module also declares an FFI function of that name. In that case the call
reaches the FFI declaration, which is how a wrapper such as
`(fn sqrt ((x Float)) ... (sqrt x))` calls the C `sqrt`.

## 5. Memory Model

### 5.1 Arena Allocation (Primary)

Most allocations use arenas for simplicity and performance:

```
(fn handle-request ((req Request))
  (@intent "Handle incoming request")
  (with-arena 4096
    (let ((user (parse-user arena req))
          (response (process arena user)))
      (send-response response))))
; Arena automatically freed at end of with-arena
```

**Named arenas** use the `:as` keyword to bind a custom name instead of `arena`:

```lisp
;; Syntax: (with-arena :as <name> <size> <body...>)
(with-arena :as scratch 4096
  (arena-alloc scratch 256))  ; Uses 'scratch' instead of 'arena'
```

Named arenas are useful when:
- **Nesting arenas**: Avoid shadowing the outer arena's binding
- **Semantic clarity**: Name arenas by purpose (e.g., `scratch`, `output`, `parse-arena`)
- **Multiple lifetimes**: Keep data in separate arenas with different lifetimes

```lisp
(fn process-with-scratch ((out Arena) (input String))
  (@intent "Parse in a scratch arena, build the result in the caller's")
  (@alloc out)
  (with-arena :as scratch 4096
    ;; scratch arena for temporary allocations
    (let ((temp (parse scratch input)))
      ;; the result goes in `out`, which the caller owns and outlives scratch
      (build-result out temp))))
;; scratch is freed before process-with-scratch returns
```

**The arena is freed on every exit from the block** -- falling off its end,
the block's value being the function's return value, an explicit
`(return x)` inside it, or a `(break)` / `(continue)` that leaves it for a
loop outside it. A `break` or `continue` frees only the arenas opened inside
the loop it leaves; arenas opened outside that loop stay live. A value that leaves the block, whether as its result
or through a `return`, is computed while the arena is still live and handed
back after it is freed. It must therefore not point into that arena: return
a scalar, or build what you return in an arena that outlives the block,
typically one the caller passes in. Returning data that lives in the scoped
arena is a use-after-free. The compiler does not yet reject it.

**Arena cap.** All arenas in a program together may hold at most 256 MB by
default; an allocation past the cap aborts with `SLOP: arena allocation cap
exceeded`. Raise or lower it with `slop build --arena-cap BYTES` or
`arena_cap = N` under `[build]` in slop.toml; `--no-arena-cap` (or
`no_arena_cap = true`) removes it. The native tools themselves are built
without the cap, so the size of a program they can parse or transpile is
bounded by the machine, not by this limit.

Named and unnamed arenas can be mixed:

```lisp
(with-arena :as main 8192
  (with-arena 1024           ; Binds 'arena', shadows nothing
    (arena-alloc arena 100)
    (arena-alloc main 200))) ; Both accessible
```

### 5.2 Ownership (When Needed)

For data that outlives a request:

```
(type Connection (record
  (socket (ScopedPtr Socket))    ; Freed when Connection is freed
  (buffer (ScopedPtr Bytes))))

(fn connection-close ((conn (ScopedPtr Connection)))
  (@intent "Close connection and free resources")
  ; Compiler generates cleanup code
  ...)
```

### 5.3 Borrowing (Views)

For read-only access without ownership, pass the value itself: a `String` is
already a `{len, data}` view, and an unmarked parameter is read-only. A
dedicated `(Slice T)` view type is planned (section 10).

```
(fn process-name ((name String))
  (@intent "Process a name without copying")
  (@pure)
  ; name is a view of the caller's bytes; no allocation or freeing
  ...)
```

## 6. C Mapping

### 6.1 Types

```
SLOP                    C
────                    ─
(Int)                   int64_t
(Int 0 .. 255)          uint8_t (with range check)
(I32)                   int32_t
(U64)                   uint64_t
(Float)                 double
(F32)                   float
(F64)                   double
(Bool)                  uint8_t
(String)                slop_string
(Bytes)                 slop_bytes
(List T)                slop_list_T
(Array T n)             T[n]
(Map K V)               slop_map*   (a handle; see Maps)
(Set T)                 slop_map*   (a handle; see Maps)
(enum a b c)            enum { a, b, c }
(record (x T) (y U))    struct { T x; U y; }
(union (a T) (b U))     struct { uint8_t tag; union { T a; U b; } data; }
(union (a T1 T2))      struct { uint8_t tag; union { struct { T1 f0; T2 f1; } a; } data; }
(Ptr T)                 T*
(ScopedPtr T)           T* (with cleanup)
(Fn (A B) -> R)         R (*)(A, B)
(Chan T)                slop_chan_T (struct generated for each element type)
(Thread T)              slop_thread_T (struct generated for each result type)
```

#### Range Type Optimization

The transpiler automatically selects the smallest C integer type that fits the range:

```
(Int 0 .. 255)          → uint8_t
(Int 0 .. 65535)        → uint16_t
(Int -128 .. 127)       → int8_t
(Int -32768 .. 32767)   → int16_t
(Int 0 ..)              → int64_t (unbounded)
```

#### Range Checking

Only integer ranges, `(Int lo .. hi)`, are enforced. A bound is an integer
literal on its own side of a single `..`; `(Int 0 .. MAX)`, `(Int 0 127)` and
`(Int 5 .. 3)` are checker errors. A range over any other base -- `(U8 0 .. 9)`,
`(Float 0.0 .. 1.0)`, or a `String`, `Bytes` or `List` length -- is accepted
with a warning that it is not enforced yet.

A value narrows into a range type wherever it flows into a range-typed place:

```
(let ((p Pct e)) ...)            ; a typed let
(set! p e)  (set! r f e)         ; set! of a variable or a field
(f e)                            ; an argument to a range-typed parameter
e as the result of a fn          ; its tail value, or (return e)
(record-new R (f e))  (R ... e)  ; a record field
(list-push xs e)  (list-set xs i e)  (map-put m k e)  ; a container element
(cast Pct e)                     ; a cast: checked, not an escape hatch
```

Widening is free: a range-typed value may go anywhere an `Int`, or a wider
range, is expected.

At each narrowing point the checker compares the value's interval with the
target range:

- **A value known at compile time** -- a literal, a `(const N Int v)`, or
  arithmetic on those -- that lies outside the range is an **error**:
  `argument 1 to 'bump': 130 is outside Pct (Int 0 .. 100)`.
- **A value whose interval cannot meet the range** is a **warning**. Intervals
  come from declared range types and are carried through `+ - *`, `if`/`cond`/
  `match` and `min`/`max`: for a `Pct n`, `(+ n 200)` is in `[200 .. 300]`, and
  returning it as a `Pct` is reported as always outside.
- **A value whose interval overlaps the range** is not reported.

An interval belongs to a value, never to a name: an untyped `let` binds the
value's type without it, since a pointer from `(addr x)` could later change `x`.
A typed `let` binds its declared range.

Every other narrowing is checked at run time. The value is tested at full
`int64_t` width before it is stored, so 300 aimed at a `uint8_t`-backed
`(Int 0 .. 255)` fails instead of wrapping to 44. A failure aborts:

```
SLOP range check failed: 130 is not in Pct (Int 0 .. 100) at r.slop:7:5
```

A check is left out where the value is known to fit: an in-range literal, a
value whose interval (above) lies inside the range, or a sized integer whose
width does (a `U8` into `(Int 0 .. 255)`).

Unlike contracts, range checks are on in every build, as Ada's are: a range is
part of the type, not an assertion. `slop build --no-range-checks` (or
`no_range_checks = true` under `[build]` in slop.toml) compiles them out, like
GNAT's `-gnatp`. A value outside its range is then undefined -- in practice it
wraps to fit the storage type.

`TypeName_new(v)` is generated for each named range and checks the same way.

### 6.2 Contracts

```
SLOP                    C
────                    ─
(@pre (> x 0))          SLOP_PRE(x > 0, "x > 0")
(@post (> $result 0))   SLOP_POST(result > 0, "result > 0")

; In debug mode: assertion
; In release mode: removed or __assume()
```

### 6.3 C Names and Packages

Every definition of a module gets a C name that is unique within a program
built from more than one library:

```
Package   Module   SLOP name     C name
-------   ------   ---------     ------
(none)    engine   run           engine_run
(none)    engine   Rule          engine_Rule
pkg-a     engine   run           pkg_a_engine_run
pkg-a     engine   Rule          pkg_a_engine_Rule
std       strlib   trim          std_strlib_trim
mylib     mylib    Config        mylib_Config
```

Hyphens become underscores. A module named like its package, the usual
shape of a one-module library, uses the name once. Functions, types, constants, enum and union
variants, and the derived names built from a type (`slop_option_pkg_a_engine_Rule`,
`pkg_a_engine_Rule_new`) all follow the same rule. A function with `:c-name`
is defined under that name alone, with a `#define` alias from the qualified
name for SLOP callers.

The package of a module is the `[project] name` of the nearest `slop.toml`
at or above the module's file; a `slop.toml` without a `[project] name` is
passed over. A module under no such file has no package and keeps the plain
`<module>_<name>` form. The standard library is the package `std`. The
toolchain finds each module's package when it resolves imports and passes it
to the native tools as `--package MODULE=NAME`; code that drives
`slop-compiler transpile` or `slop-tester` directly passes the same flags.

Two libraries can therefore each have a module named `engine` with a
function named `run`: `pkg_a_engine_run` and `pkg_b_engine_run` link into
one program. For the same reason, a library that another library depends on
must be built, and vendored, under one package name: a call compiled into
the dependent resolves to the dependency's qualified names.

A package name is limited to letters, digits, `_` and `-`, starting with a
letter or `_`. A package may be named `slop-foo`: its names start with
`slop_foo_`, and the transpiler tells them from the runtime's own `slop_`
names by the packages it was given. The one name refused is the bare `slop`,
whose module `list` would sit at `slop_list_`, the prefix of the generated
containers.

#### Runtime ABI

`slop_runtime.h` is mostly `static inline`, so the layout of every runtime
type and the behaviour of the arena, intern pool, map and thread code are
compiled into each translation unit that includes it. Generated C compiled
against the header of a different SLOP release would link and misbehave.

The header defines `SLOP_RUNTIME_ABI`, an integer that changes whenever
generated code could observe a difference: a runtime struct's layout, the
signature or semantics of a runtime function or macro that generated code
calls, or what the `SLOP_*_DEFINE` macros expand to. ABIs are named by year
and a counter within it, `2026-1`, `2026-2`, and the macro carries that as
`YYYYNN`: `202601`, `202602`. Every generated module records the ABI it was
generated for and refuses, with `#error`, to compile against a header of
another ABI, or one with no `SLOP_RUNTIME_ABI` at all:

```c
#include "slop_runtime.h"
#ifndef SLOP_RUNTIME_ABI
#error "this module was generated for SLOP runtime ABI 2026-1 (SLOP_RUNTIME_ABI 202601), but slop_runtime.h predates ..."
#elif SLOP_RUNTIME_ABI != 202601
#error "this module was generated for SLOP runtime ABI 2026-1 (SLOP_RUNTIME_ABI 202601), which this slop_runtime.h does not provide ..."
#endif
```

A build that vendors the runtime header can therefore mix generated C from
any releases that share an ABI number, and need not pin them to one release.
The toolchain's own build observes the check too: after a bump,
`make build-native` compiles the previous compiler's output against the
previous runtime header (the bootstrap snapshot's) before rebuilding against
the current one.

A bump orphans every generated C file until it is regenerated, and a missed
bump compiles old generated C against a runtime it was not generated for,
so a change to `slop_runtime.h` must decide between the two explicitly: a
pull request that changes the header either raises `SLOP_RUNTIME_ABI` (never
backwards) or carries a line `ABI: unchanged, <why generated code cannot
tell>` in its body. CI (`scripts/check_runtime_abi_bump.sh`) refuses a header
change that does neither.

The intern pool (`slop_global_intern_pool`) and the allocation counter
(`slop_global_allocated`) are one object per program, shared by every
translation unit, so strings interned by one library's code are the strings
another library's code sees.

## 7. Verification Levels

```
1. Parse-time
   - S-expression well-formed
   - Keywords recognized

2. Generation-time (LLM self-check)
   - Holes have valid types
   - Intent matches implementation

3. Compile-time  
   - Type inference and checking
   - Range narrowing of compile-time-known values (6.1, Range Checking)
   - Contract consistency
   - Exhaustiveness checking
   - Memory safety (ownership/borrowing)

4. Test-time
   - @example execution
   - @property testing
   - Contract assertion (debug builds)

5. Runtime
   - Range bounds checking, in every build unless --no-range-checks (6.1)
   - @pre/@post assertions (debug mode)
   - Null checks (debug mode)
```

### 7.1 Executable Examples

`slop test` compiles every `@example` into a test alongside the module's own
compiled code, so an argument may be any expression the module can evaluate —
a literal, a call to one of its functions, or a call to an imported one. The
harness supplies `arena` where the example names it.

Each example produces exactly one of four outcomes, counted separately:

| Outcome | Meaning |
|---|---|
| `PASS` | Ran, and the result matched. |
| `FAIL` | Ran, and the result did not match. |
| `ERROR` | Could not be compiled into a test — an unresolved name, or `...` in an argument. |
| `RAN (no assertion)` | Ran, but the expected value was a bare `_`, so nothing was compared. |

`slop test` exits non-zero if any example failed **or** could not be run. An
example that cannot be compiled is a defect in the example: fix it or delete it.
It is never reported as a pass.

`_` inside the expected value means "do not compare this position", so a result
whose fields are not all reproducible can still be pinned:

```lisp
(@example (3) -> (some (Node 3 _)))   ; asserts presence and the first field only
```

A bare `_` as the whole expected value asserts nothing at all; the call still
runs, which catches a crash, but the outcome is reported as `RAN (no assertion)`
rather than as a pass.

### 7.2 SMT Contract Verification

SLOP uses Z3 for compile-time contract verification. The verifier automatically:
- Checks contract consistency (pre doesn't contradict post)
- Proves a range return type: every value returned must fit (#265). Range
  bounds of parameters, fields and callee results are assumed, which is sound
  because each is checked at run time where it is stored (6.1). A narrowing
  inside the body is not yet an obligation; its run-time check stands
- Recognizes loop patterns (filter, count, fold) and generates axioms

**Escape hatches** when automatic verification fails:
- `@assume`: Trust assertion without proof
- `@loop-invariant`: State an invariant for a loop the verifier does not recognize; it is proved (on entry and for every iteration) before it is used

See REFERENCE.md for recognized patterns and verification details.

## 8. Standard Library

Minimal runtime (~500 lines of C):

```
; Memory
(arena-new size) -> Arena
(arena-alloc arena size) -> (Ptr U8)
(arena-free arena) -> Unit
(with-arena size body) -> T              ; Scoped arena, binds 'arena'
(with-arena :as name size body) -> T     ; Named arena, binds 'name'

; Strings
(string-new arena cstr) -> String
(string-len s) -> (Int 0 ..)
(string-concat arena a b) -> String
(string-eq a b) -> Bool
(string-push-char arena s c) -> String             ; append a U8 char to a string
(int-to-string arena n) -> String                  ; Convert integer to string

; Lists (homogeneous, type-safe)
(list-new arena Type) -> (List Type)   ; Type parameter required for type safety
(list-push list item) -> Unit          ; Grows the list in its own arena
(list-push list item :arena a) -> Unit ; Grows it in a, for this push
(list-get list index) -> (Option T)
(list-set list index value) -> Bool    ; Overwrite in place; false if out of range
(list-pop list) -> (Option T)          ; Remove and return last element
(list-len list) -> (Int 0 ..)

; Maps (homogeneous, type-safe)
(map-new arena KeyType ValueType) -> (Map KeyType ValueType)  ; Type parameters required
(map-put map key val) -> Unit            ; Grows the table in the map's own arena
(map-put map key val :arena a) -> Unit   ; Grows it in a, for this put
(map-get map key) -> (Option V)
(map-has map key) -> Bool
(map-keys map) -> (List K)               ; Return list of all keys (order: see for-each)
(map-keys map :arena a) -> (List K)      ; ... built in a
(map-remove map key) -> Unit             ; Remove key from mutable map
(map-len map) -> (Int 0 ..)              ; Number of entries, O(1)
;
; A Map or Set value is a handle: copies of it -- a record field copied with
; its record, an argument -- share one table, so a map-put or set-put through
; any copy is seen through all of them. The table stores its keys and values
; themselves: map-put and set-put copy the key and value in (an overwrite
; replaces the value in place), and map-get and for-each copy them out, so
; changing what map-get returned never changes the map -- except through a
; handle inside it (a Map, Set or Ptr value, or a List's elements).
;
; A put that fits allocates nothing.
;
; A collection's own arena. A List, Map or Set records the arena it was made
; in: the one given to list-new, map-new or set-new, or, for a literal,
; map-keys or set-elements, the one it was built in. list-push, map-put and
; set-put grow it there, whatever arenas are in scope at the push, and a
; :arena a after the operands grows it in a for that call instead (the
; collection keeps its own for the next). Either way the arena grown in must
; live as long as the collection is used. A List with no arena -- a copy of a
; module-level const list, or a List field nothing set -- aborts when a push
; has to grow it.
;
; Only one thread may allocate from an arena at a time. A thread growing a
; collection whose arena another thread is using names an arena of its own
; with :arena.
;
; The arena in scope. A list or set literal, map-keys and set-elements without
; :arena, and the environment of a capturing lambda, allocate in a variable
; named `arena` if there is one (the unnamed with-arena form and the usual
; (arena Arena) parameter bind it), else in the one Arena variable in scope.
; With two or more and none named `arena` -- a parameter and a
; (with-arena :as scratch ...), say -- it is a transpiler error, since either
; guess can be wrong: what the function returns must not go in scratch. Name
; the arena with :arena, or, for a lambda's environment, bind it as `arena`:
; (let ((arena a)) (fn ...)).

; Options
(some val) -> (Option T)
(none) -> (Option T)
(is-some opt) -> Bool                    ; Tag test: does it hold a value?
(is-none opt) -> Bool                    ; Tag test: is it empty?
;
; is-some / is-none read only the tag, never the payload, so they apply to any
; (Option T) -- including one whose T has no structural equality and so could
; not be compared even in principle. Use match when you need the value; these
; are for the case where you do not.
;
; Both names are reserved, like every other builtin - see "Reserved names" at
; the end of this section.

; Sets (homogeneous, type-safe)
(set-new arena ElementType) -> (Set ElementType)  ; Create empty set
(set Type e1 e2...)                               ; Set literal
(set Type e1 e2... :arena a)                      ; ... built in a
(set-put set element) -> Unit                     ; Add element; grows in the set's own arena
(set-put set element :arena a) -> Unit            ; Grows it in a, for this put
(set-has set element) -> Bool                     ; Check if element exists
(set-remove set element) -> Unit                  ; Remove element from set
(set-elements set) -> (List T)                    ; Get all elements as list (order: see for-each)
(set-elements set :arena a) -> (List T)           ; ... built in a
(set-len set) -> (Int 0 ..)                       ; Number of elements, O(1)

; Results and options
(ok val) -> (Result T E)
(error e) -> (Result T E)
(is-some opt) -> Bool
(is-none opt) -> Bool
(unwrap opt) -> T        ; Option only; checked under --debug (SLOP_DEBUG)
; Inspect a Result with match. (is-ok/is-error are planned, see section 10.)

; Time
(now-ms) -> (Int 0 ..)
(sleep-ms ms) -> Unit

; I/O
(print val) -> Unit       ; Print value to stdout (no newline)
(println val) -> Unit     ; Print value to stdout with newline
```

**Type inference:** `print`/`println` accept String, Int, Bool, or Float and emit the appropriate printf format.

**Note:** The functions above are BUILTINS - no import needed. For additional string
operations (starts-with, contains, trim, parse-int, etc.), import from strlib:

```
(import strlib (starts-with ends-with contains trim parse-int float-to-string))
```

**Reserved names.** Every builtin above is lowered *by name*: the transpiler
decides what a call means from the head symbol, before it consults the function
registry. So a definition of one could never take effect, and defining a
function, type, FFI function or `ffi-struct` with one of these names is a
compile error:

```
(fn list-len ((n Int))                   ; error: 'list-len' is a builtin and
  (@intent "...")                        ;        cannot be redefined as a
  (@spec ((Int) -> Int))                 ;        function - rename it
  (+ n 1))
```

The reserved set is every name the transpiler dispatches on, which is all of the
above together with the syntactic forms (`if`, `let`, `match`, `for-each`,
`with-arena`, `cast`, `deref`, `quote`, and the rest). Names in an imported
library - `starts-with`, `substring`, `join`, `spawn` and so on - are ordinary
functions and are **not** reserved; only what the transpiler lowers itself is.
The literals `true`, `false`, `nil`, `none` and `unit` are reserved too, and
for every kind of name, variables and parameters included (§3.6).

### 8.1 Concurrency (thread library)

For concurrency primitives, import from the thread library. It is built on the
runtime's portable threads and locks: pthreads on POSIX (link `pthread` where
libc doesn't include it), the Win32 thread API on Windows, which needs no
library:

```
(import thread (chan chan-buffered chan-close send recv try-recv spawn join))
```

**Types:**

```
(Chan T)                 ; Typed channel for inter-thread communication
(Thread T)               ; Thread handle returning T when joined

ChanError                ; Error enum: closed, would-block, send-on-closed
```

**Channel Operations:**

```
; Channel creation (explicit type argument required)
(chan Type arena) -> (Ptr (Chan T))              ; Unbuffered channel (synchronous)
(chan-buffered Type arena capacity) -> (Ptr (Chan T))  ; Buffered channel
(chan-close ch) -> Unit                     ; Close channel

; Send/receive
(send ch value) -> (Result Unit ChanError)  ; Blocking send
(recv ch) -> (Result T ChanError)           ; Blocking receive
(try-recv ch) -> (Result T ChanError)       ; Non-blocking receive
```

**Thread Operations:**

```
(spawn arena func) -> (Ptr (Thread T))      ; Spawn thread running func(); its handle,
                                            ; and a closure's env, go in arena
(join thread) -> T                          ; Wait for thread, return result
```

A `spawn` whose thread cannot be started -- the process is out of threads,
say -- aborts the program with `SLOP: spawn: cannot start a thread`, as an
arena that cannot get memory does. It never returns a handle for a thread
that is not running, so work split across threads cannot silently lose a
share. A `join` that cannot wait for its thread aborts the same way.

The function a thread runs must not capture a `mut` variable, which it
would reach by reference after its scope may have ended; it is a compile
error (see **Captures** in section 3).

**Usage Pattern:**

```lisp
(with-arena 4096
  (let ((ch (chan-buffered Int arena 10)))  ;; Buffered channel for Int
    (let ((producer (spawn arena (fn ()
        (do
          (for (i 1 11) (send ch i))
          (chan-close ch)
          0)))))
      ;; Consume in main thread
      (let ((mut sum 0)
            (mut open true))
        (while open
          (match (recv ch)
            ((ok val) (set! sum (+ sum val)))
            ((error _) (set! open false))))
        (join producer)
        sum))))  ;; Returns 55
```

**Memory:** All channel and thread allocations use arenas. Channels should be
created within `with-arena` blocks and will be cleaned up when the arena is freed.

## 9. FFI

SLOP provides direct access to C libraries through FFI declarations. C libraries are the SLOP ecosystem.

### 9.1 Function Declarations

```
(ffi "header.h"
  (func-name ((param1 Type1) (param2 Type2)) ReturnType)
  ...)
```

Example:
```
(ffi "openssl/sha.h"
  (SHA256 ((data (Ptr U8)) (len U64) (out (Ptr U8))) (Ptr U8)))

(ffi "stdio.h"
    (printf ((fmt (Ptr Char))) Int :variadic)) ;; allow variadic arguments
    
(ffi "curl/curl.h"
  (curl-easy-init () (Ptr CurlHandle))
  (curl-easy-setopt ((handle (Ptr CurlHandle)) (opt Int) (val (Ptr U8))) Int))

;; Use directly
(fn hash-data ((arena Arena) (data Bytes))
  (@intent "Hash data with SHA256")
  (let ((out (cast (Ptr U8) (arena-alloc arena 32))))
    (SHA256 data.ptr data.len out)
    (bytes-from-ptr out 32)))
```

**Constants**: The `ffi` form can also declare constants from C headers:

```
(ffi "stdio.h"
  (SEEK_SET Int)    ;; constant - (name Type)
  (SEEK_CUR Int)
  (EOF Int)
  (fclose ((file (Ptr Void))) Int))  ;; function - (name ((params)) ReturnType)
```

Constants are distinguished from functions by having a type symbol as the second element instead of a parameter list. No C code is emitted - the symbol passes through directly to C.

### 9.2 Struct Declarations

Map C structs for field access:

```
(ffi-struct "netinet/in.h" sockaddr_in
  (sin_family U16)
  (sin_port U16)
  (sin_addr U32)
  (sin_zero (Array U8 8)))

;; Access fields with dot notation
(fn make-sockaddr ((arena Arena) (port (Int 1 .. 65535)))
  (let ((addr (cast (Ptr sockaddr_in) (arena-alloc arena (sizeof sockaddr_in)))))
    (set! addr.sin_family 2)       ; AF_INET
    (set! addr.sin_port (htons port))
    (set! addr.sin_addr 0)         ; INADDR_ANY
    addr))
```

**C name override**: When the SLOP name differs from the C struct name, use `:c-name`:

```
(ffi-struct "sys/stat.h" stat_buf :c-name "stat"
  (st_size I64)
  (st_mode U32))
```

This maps `stat_buf` in SLOP to `struct stat` in C (the `struct` prefix is added automatically for non-`_t` types).

### 9.3 C Inline Escape Hatch

For C expressions SLOP doesn't model yet:

```
(c-inline "INADDR_ANY")                    ; C constant
(c-inline "sizeof(struct sockaddr_in)")    ; Complex sizeof
(c-inline "((struct foo){.x = 1})")        ; Compound literal
```

### 9.4 FFI-Only Types

#### Char

The `Char` type exists solely for FFI interop with C functions that use `char*`.

In C, `char`, `signed char`, and `unsigned char` are three distinct types:
- `I8` maps to `int8_t` (typically `signed char`)
- `U8` maps to `uint8_t` (typically `unsigned char`)
- `Char` maps to `char` (distinct from both)

Use `(Ptr Char)` when declaring FFI functions that expect `char*`:

```lisp
;; C stdlib functions require char*, not uint8_t*
(ffi "stdlib.h"
  (strtol ((s (Ptr Char)) (endptr (Ptr (Ptr Char))) (base Int)) I64))

;; Calling with a cast from String.data
(strtol (cast (Ptr Char) (. my-string data)) ...)
```

**Important:** `Char` should only be used at FFI boundaries. For general SLOP programming, use `U8` for byte data and `String` for text.

### 9.5 Build Integration

Link required libraries when building:

```bash
slop build app.slop -o app -lssl -lcrypto -lcurl -lpq
```

## 10. Planned, Not Implemented

These forms appear in earlier drafts of this specification and are part of
the intended design, but the compiler does not implement them. Using one is
an error (usually "undefined function" or "Unknown top-level form"). Do not
generate them.

| Form | Intended meaning | Use instead |
|---|---|---|
| `(array e1 e2 ...)` | Fixed array literal | `(list T e1 e2 ...)` |
| `(put expr field value)` | Functional record update | `(let ((mut c expr)) (set! c field value) c)` |
| `(try expr (catch pattern body))` | Handle an error in place | `match` on the Result, or `(? expr)` |
| `(is-ok r)`, `(is-error r)` | Test a Result's tag | `(match r ((ok _) true) ((error _) false))` |
| `(unwrap r)` on a Result | Take the ok value | `match`; `unwrap` is Option-only |
| `(alias Name Type)` | Type alias | `(type Name Type)` |
| `(Slice T)` | View into an array or list | `(List T)` or `(Ptr T)` plus a length |
| `(OptPtr T)` | Nullable pointer | `(Ptr T)`, which may be `nil` |
| `(impl name params body)` | Function without annotations | `fn` with `@intent` and `@spec` |
| `(array p1 ...)` pattern | Match a fixed array | index with `@` |
| `(list p1 p2 \| rest)` pattern | Destructure a list | `list-get`, `list-len` |
| `(record Type (f p) ...)` pattern | Destructure a record | `(. r f)` |
| `(union Tag p)` pattern | Variant match | `(Tag p)` |
| `(guard p when e)` pattern | Guarded arm | test inside the arm body |
