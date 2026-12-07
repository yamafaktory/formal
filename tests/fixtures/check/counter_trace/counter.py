import json


def step(count, action):
    if action == "twice":
        return count + 3 if count == 2 else count + 2
    return count + 2 * action["add"]["n"]


def record(actions):
    count, trace = 0, []
    for action in actions:
        count = step(count, action)
        trace.append({"action": action, "state": {"count": count}})
    return trace


if __name__ == "__main__":
    runs = [["twice", {"add": {"n": 3}}], ["twice", "twice"]]
    print(json.dumps([record(actions) for actions in runs]))
