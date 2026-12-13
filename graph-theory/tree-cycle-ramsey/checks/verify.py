"""Run the shared verifier for the tree–cycle formula."""

import runpy
import sys
from pathlib import Path

if __name__ == "__main__":
    project = Path(__file__).resolve().parents[1]
    sys.argv.insert(1, str(project))
    runpy.run_path(str(project.parents[1] / "checks/verify.py"), run_name="__main__")
