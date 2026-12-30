"""
Regression test for #463: recv on a (Chan T) parameter passed by value.

recv takes (Ptr (Chan T)). Generic calls unify argument types into bindings
but never check them against the formals, so passing a (Chan Int) value
passed `slop check` and only failed later in the C compiler. The checker must
reject it with a pointer/Chan error instead.
"""

import os
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

ISSUE_PROGRAM = """\
(module byval
  (export main)
  (import thread (chan-buffered send recv ChanError))
  (fn first ((ch (Chan Int)))
    (@intent "receive one value")
    (@spec (((Chan Int)) -> Int))
    (match (recv ch)
      ((ok v) v)
      ((error _) 0)))
  (fn main ()
    (@intent "entry")
    (@spec (() -> Int))
    0))
"""


def test_recv_on_value_chan_is_rejected(tmp_path):
    """slop check must reject a (Chan Int) value passed for recv's (Ptr (Chan T))."""
    source = tmp_path / "byval.slop"
    source.write_text(ISSUE_PROGRAM)

    env = os.environ.copy()
    env["SLOP_HOME"] = str(REPO)
    result = subprocess.run(
        [sys.executable, "-m", "slop.cli", "check", str(source)],
        capture_output=True,
        text=True,
        env=env,
        cwd=REPO,
    )
    output = result.stdout + result.stderr

    assert result.returncode != 0, f"slop check accepted the program:\n{output}"
    assert "recv" in output, output
    assert "argument 1" in output, output
    assert "Chan" in output and "Ptr" in output, output
