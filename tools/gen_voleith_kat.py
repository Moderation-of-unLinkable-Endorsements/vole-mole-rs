#!/usr/bin/env python3
# Copyright 2026 The vole-mole Authors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Generate testdata/voleith_kat.txt from upstream's VOLEitH.

Usage: gen_voleith_kat.py <vole-mole> [<output>]

where <vole-mole> is a checkout of https://github.com/cloudflareresearch/vole-mole, and <output>
defaults to testdata/voleith_kat.txt. The upstream build directory (<vole-mole>/build) is set up
with Meson if needed, and the upstream libraries are built with Ninja. tools/gen_voleith_kat.cpp is
then compiled with the flags of upstream's own sources, linked against those libraries, and run.
"""
import json
import os
import shlex
import subprocess
import sys
import tempfile

LIBS = [
    "libvole-mole.a",
    "subprojects/faest-arch-opt/libfaest.a",
    "subprojects/xkcp/libxkcp.a",
    "subprojects/faest-arch-opt/librandomness_os.a",
    "subprojects/pqov/libpqov.a",
]

here = os.path.dirname(os.path.abspath(__file__))
upstream = os.path.abspath(sys.argv[1])
output = os.path.abspath(sys.argv[2] if len(sys.argv) > 2 else os.path.join(here, "..", "testdata", "voleith_kat.txt"))
build = os.path.join(upstream, "build")

if not os.path.exists(os.path.join(build, "build.ninja")):
    subprocess.run(["meson", "setup", "build"], cwd=upstream, check=True)
subprocess.run(["ninja", "-C", build, *LIBS], check=True)

# Compile with the flags of a source file of the upstream library, minus its outputs.
entry = next(e for e in json.load(open(os.path.join(build, "compile_commands.json"))) if e["file"].endswith("src/random.cpp"))
args, flags = shlex.split(entry["command"]), []
it = iter(args[1:])
for a in it:
    if a in ("-MQ", "-MF", "-o"):
        next(it)
    elif a not in ("-MD", "-c") and not a.startswith("-Ilibvole-mole.a.p") and not a.endswith(".cpp"):
        flags.append(a)

with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "gen_voleith_kat")
    cmd = [args[0], *flags, "-I../tests", os.path.join(here, "gen_voleith_kat.cpp"), "-o", exe, *LIBS]
    subprocess.run(cmd, cwd=entry["directory"], check=True)
    subprocess.run([exe, output], check=True)
print(f"Wrote {output}")
