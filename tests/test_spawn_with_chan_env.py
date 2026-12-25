"""
Regression test for issue #461: a capturing lambda passed to spawn-with-chan.

The lambda captures `k` from the enclosing scope. The thread must receive the
closure environment along with the channel, so the program exits with 42
(2 received + 40 captured) rather than segfaulting.
"""

import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).parent.parent
TEST_FILE = REPO_ROOT / "tests" / "test_spawn_with_chan_env.slop"


def slop_build(test_file: Path, output: str):
    """Build a .slop file and return (returncode, stdout, stderr)."""
    result = subprocess.run(
        ["uv", "run", "slop", "build", str(test_file), "-o", output],
        capture_output=True,
        text=True,
        cwd=str(REPO_ROOT),
    )
    return result.returncode, result.stdout, result.stderr


def test_capturing_lambda_keeps_env(tmp_path):
    """A capturing lambda given to spawn-with-chan runs with its env and exits 42."""
    output = str(tmp_path / "test_spawn_with_chan_env")
    rc, stdout, stderr = slop_build(TEST_FILE, output)

    assert rc == 0, f"Build failed: {stderr}"
    assert "error:" not in stderr, f"Unexpected error: {stderr}"

    run = subprocess.run([output], capture_output=True)
    assert run.returncode == 42, (
        f"Expected exit 42, got {run.returncode} "
        "(139 means the thread lost the lambda's environment)"
    )
