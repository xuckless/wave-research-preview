"""Whoever imports this keeps what `wave build` makes in target/cache, and not in the cache of whoever works here."""
import os
from pathlib import Path

os.environ["WAVE_CACHE"] = str(Path(__file__).resolve().parent.parent / "target" / "cache")
