package main

import "net"

func main() {
	listener, err := net.Listen("tcp", "127.0.0.1:9000")
	if err != nil {
		panic(err)
	}
	for {
		stream, err := listener.Accept()
		if err != nil {
			panic(err)
		}
		go echo(stream)
	}
}

func echo(stream net.Conn) {
	defer stream.Close()
	bytes := make([]byte, 4096)
	for {
		n, err := stream.Read(bytes)
		if err != nil {
			return
		}
		if _, err := stream.Write(bytes[:n]); err != nil {
			return
		}
	}
}
