"""Optional local source comparison, see README.md."""

import hashlib
import sys
import types
from pathlib import Path

import scipy.optimize
from verify import run

base = (
    Path(sys.argv[1]).resolve()
    if len(sys.argv) > 1
    else Path(__file__).resolve().parent / "upstream"
)
for rel, expected in [
    ("_shgo.py", "0ab9069facf77b209f2300d8bd398bedcede4952"),
    ("_shgo_lib/_complex.py", "b73b737aaf3513a637d011a1cbc3ed4a5bb2b212"),
    ("_shgo_lib/_vertex.py", "e47558ee7b9a181638841c34bb63603b5d37e221"),
]:
    data = (base / rel).read_bytes()
    blob = b"blob " + str(len(data)).encode() + b"\0" + data
    if hashlib.sha1(blob).hexdigest() != expected:
        raise ValueError("Unexpected Git blob for " + rel)
for name in list(sys.modules):
    if name.startswith("scipy.optimize._shgo"):
        del sys.modules[name]
scipy.optimize.__path__.insert(0, str(base))
pkg = types.ModuleType("scipy.optimize._shgo_lib")
pkg.__path__ = [str(base / "_shgo_lib")]
sys.modules[pkg.__name__] = pkg
import scipy.optimize._shgo as mod

scipy.optimize.shgo = mod.shgo
for name in ("_shgo", "_shgo_lib._complex", "_shgo_lib._vertex"):
    assert Path(sys.modules["scipy.optimize." + name].__file__).is_relative_to(base)
print("SHGO modules from SciPy v1.18.1 on this underlying runtime")
run(6, True)
