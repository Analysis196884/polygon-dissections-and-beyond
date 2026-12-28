"""Verify the additional pentagon certificate. No solver required."""
from pathlib import Path
import json
from pentagon_verify import verify
data = json.loads(Path(__file__).with_name('pentagon-new.json').read_text())
if data[:3] != [-1, 3, 2]:
    raise ValueError('Unexpected parameters')
print("Exact boundary OK. Convex cells:",verify(*data))
