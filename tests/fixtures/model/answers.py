import importlib.util
import json
import sys
from dataclasses import asdict, is_dataclass
from enum import Enum

path, name = sys.argv[1:]
spec = importlib.util.spec_from_file_location("code_under_test", path)
code = importlib.util.module_from_spec(spec)
sys.modules["code_under_test"] = code
spec.loader.exec_module(code)


def given(value):
    match value:
        case {"x": x, "y": y}:
            return code.Point(x, y)
        case str() if hasattr(code, "Color"):
            return code.Color[value]
        case _:
            return value


def spread(value, count):
    values = [value]
    while len(values) < count:
        values += values.pop()
    return values


def answer(value):
    function = getattr(code, name)
    try:
        result = function(*map(given, spread(value, function.__code__.co_argcount)))
    except (IndexError, TypeError, ValueError, ZeroDivisionError):
        return None
    if is_dataclass(result):
        return asdict(result)
    if isinstance(result, Enum):
        return result.name
    if isinstance(result, tuple):
        return result if len(result) < 3 else [result[0], result[1:]]
    return result


((function, inputs),) = json.load(sys.stdin).items()
json.dump({function: [answer(value) for value in inputs]}, sys.stdout)
