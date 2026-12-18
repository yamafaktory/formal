import importlib.util
import json
import sys


def arguments(value: list, count: int) -> list:
    return [value[0], *arguments(value[1], count - 1)] if count > 2 else value


def main(file: str, function: str, spread: str, inputs: str, answers: str, name: str) -> None:
    spec = importlib.util.spec_from_file_location(f"vendored_{function}", file)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    run = getattr(module, function)
    given = json.load(open(inputs))[name]
    found = [run(*arguments(value, int(spread))) if spread != "0" else run(value) for value in given]
    json.dump({name: found}, open(answers, "w"))


main(*sys.argv[1:])
