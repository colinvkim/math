"""Check the seven-position equality cases using the bistar enumerator."""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "bistar-star" / "checks"))
from check_star import verify  # noqa: E402


if __name__ == "__main__":
    verify(HERE / "tangent.json", 63, 30, 18, 8, boundary=True)
    verify(HERE / "quad.json", 21, 10, 6, 2, boundary=True, k4free=True)
