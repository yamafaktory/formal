import os
import socket
import sys
import threading

PORT = 3128


def copy(source: socket.socket, target: socket.socket) -> None:
    try:
        while data := source.recv(65536):
            target.sendall(data)
    except OSError:
        pass
    for end in (source, target):
        try:
            end.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass


def serve(listener: socket.socket, path: str) -> None:
    while True:
        near, _ = listener.accept()
        far = socket.socket(socket.AF_UNIX)
        far.connect(path)
        for pair in ((near, far), (far, near)):
            threading.Thread(target=copy, args=pair, daemon=True).start()


if __name__ == "__main__":
    listener = socket.create_server(("127.0.0.1", PORT))
    if os.fork() == 0:
        serve(listener, sys.argv[1])
    listener.close()
    os.execvp(sys.argv[2], sys.argv[2:])
