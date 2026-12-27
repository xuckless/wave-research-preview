"""A Go program of a test, built with the standard library alone. Nothing is fetched, and what Go keeps is in target/go."""
import os, shutil, subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GO = shutil.which("go")


def build(source, out, folder):
    env = {**os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOFLAGS": "", "GOCACHE": os.path.join(ROOT, "target", "go"), "GOTELEMETRY": "off", "GOMAXPROCS": "2"}
    subprocess.run([GO, "build", "-p", "1", "-o", out, source], check=True, env=env, cwd=folder, timeout=600)
