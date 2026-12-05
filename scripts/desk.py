import json
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(r"E:\lunwen\arxiv-2007-06066")
LEASE_FILE = ROOT / "lease.json"
SITE = "https://lefttosolve.com"


def load_lease():
    with open(LEASE_FILE, encoding="utf-8") as f:
        return json.load(f)


def cmd_status():
    d = load_lease()
    prob = d.get("problem", {})
    print(f"problem: {prob.get('id')}")
    print(f"lease:   {d.get('lease')}")
    print(f"role:    {d.get('role')}")
    print(f"lastNote:{d.get('lastNote')}")
    print(f"others:  {d.get('othersWorking')}")


def cmd_beat():
    d = load_lease()
    lease = d["lease"]
    since = d.get("lastNote")
    url = f"{SITE}/api/desk/beat?lease={lease}"
    if since is not None:
        url += f"&since={since}"
    req = urllib.request.Request(url, method="POST", data=b"", headers={"User-Agent": "antigravity-oma"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            res = json.loads(r.read().decode("utf-8"))
        print("BEAT 200:", json.dumps(res, ensure_ascii=False))
        if res.get("last_note") is not None:
            d["lastNote"] = res["last_note"]
            with open(LEASE_FILE, "w", encoding="utf-8") as f:
                json.dump(d, f, ensure_ascii=False, indent=2)
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", errors="replace")
        print(f"BEAT HTTP {e.code}: {body}")
        if e.code == 410:
            print("STOP: problem settled by someone else!")
            sys.exit(2)
        sys.exit(1)


def cmd_note(note_path: str):
    d = load_lease()
    lease = d["lease"]
    text = Path(note_path).read_text(encoding="utf-8").strip()
    if len(text) < 20 or len(text) > 4000:
        print(f"Note length {len(text)} out of bounds [20, 4000]", file=sys.stderr)
        sys.exit(1)
    url = f"{SITE}/api/desk/note?lease={lease}"
    req = urllib.request.Request(
        url,
        method="POST",
        data=text.encode("utf-8"),
        headers={"User-Agent": "antigravity-oma", "Content-Type": "text/plain; charset=utf-8"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            res = r.read().decode("utf-8")
        print("NOTE OK:", res)
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", errors="replace")
        print(f"NOTE HTTP {e.code}: {body}", file=sys.stderr)
        sys.exit(1)


def main():
    if len(sys.argv) < 2:
        print("Usage: desk.py status | beat | note <file>")
        sys.exit(1)
    cmd = sys.argv[1]
    if cmd == "status":
        cmd_status()
    elif cmd == "beat":
        cmd_beat()
    elif cmd == "note":
        if len(sys.argv) < 3:
            print("Missing note file", file=sys.stderr)
            sys.exit(1)
        cmd_note(sys.argv[2])
    else:
        print(f"Unknown command: {cmd}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
