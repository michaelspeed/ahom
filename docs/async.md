# Asynchronous tasks

A task that waits must not hold a thread of the system, and starting one must be cheap. There is no `async` and no `await`: a function that waits looks like any other. `scope`, `spawn`, `join`, `race`, `sleep`, `channel`, `Lock` and `Net` stay as they are. All of this is in the runtime (`compiler/rt`).

## How it works

- **A task** has a stack of its own and a small record (`Local` in `world.ah`), which generated code finds through a word that each thread has. `ahom_raw_switch` saves the registers that a call keeps, changes the stack pointer and loads the registers of the other side. It is a few instructions for each processor, in `native/raw.ah`. Windows has such a switch itself, fibers, and those also move what the system knows about the stack.
- **Workers** (`workers.ah`) are threads that run tasks, one for each processor. Each has a queue, and takes from the others when its own is empty. `spawn` only puts a small note into a queue. A task gets its stack when it starts, and the stack goes to the next task when it ends.
- **Waiting** (`task.ah`): a task puts itself into a table under the address that it waits for, looks once more whether it still has to wait, and goes back to its worker. Whoever changes something at that address wakes it. A time limit is one more place where it is listed, and so is the group that a `race` can stop.
- **Sockets and timers** (`events_*.ah`, `timers.ah`): a worker without work waits for the system, with kqueue on macOS, epoll on Linux and `WSAPoll` on Windows, until the next timer is due. If all workers are busy, they look now and then.
- **Calls that block**, such as those for files, programs and names of computers, say so, and another worker takes the place of theirs. For everything else that keeps a worker for long, such as a function in C or a long computation, there is a watcher, which looks every 10 ms: if tasks are waiting for a worker and one has not changed its task since the last look, it no longer counts, and another one starts. So a task can never keep others from running, as with threads.

## Choices

- **The first task stays on its thread**, because macOS lets only the first thread open windows. While it waits, that one thread waits.
- **Stacks** have 256 MB of addresses, as before, because the prover of the compiler needs a lot. Only pages that were touched take memory. Generated code compares the stack pointer with a limit 1 MB above the end, which leaves room for functions in C, and reports a full stack. At the end are 64 KB that nobody can touch. On Linux only the first 8192 stacks have them, because each one splits an area of memory, and a program can have 65530 of those. When nothing runs for 50 ms, unused stacks give their memory back.
- **Deadlocks:** a counter knows how many tasks run or wait for the system or the time. If it reaches zero, every task waits for another one, and the program panics as before.
- **`#[every_order]`** uses the same tasks with one worker, and decides itself who goes on.

## Limits

- A task is only taken off its worker when it waits, sleeps, or asks `stopped()`. The watcher helps the others after 10 to 20 ms, one round of workers at a time, so fifty calls of C that wait 50 ms each take about 230 ms on ten processors. There are at most 1024 workers.
- A waiting task takes about 33 KB on macOS: one page of stack and one that lists the pages of this stack, 16 KB each. Systems with pages of 4 KB should need less.
- Every change of a `Lock` wakes all tasks that wait in `when`, `send` or `recv` for that lock, as before. Thousands of them at one lock are slow.
- The first task and the others wake each other through the system. When other programs keep all processors busy (30 of them on ten processors), a message there and back took about 60 µs, and 6 µs with a thread for each task.
- The system limits open files. Ten thousand connections need `ulimit -n` to allow them.
- On Windows, the list of sockets goes to the system each time, which is slow for many thousands, and `connect` keeps a thread.
- The tests run on real Linux, macOS and Windows systems for every push. On a Mac, `crates/ahom/tests/linux.c` and `windows.c` also take the place of the other two. The times below were only measured on a Mac.
- Programs that were linked with the runtime in Rust still have a thread for each task.

`AHOM_WORKERS=1` in the environment sets how many workers there are, which helps to find mistakes.

## Measured

On an Apple computer with ten processors, which also did other work. Before means one thread for each task.

| | before | now |
|---|---|---|
| spawn and join 10,000 tasks | 105 to 177 ms | 10 ms |
| spawn and join 100,000 tasks | 0.97 to 1.73 s | 0.08 s |
| 10,000 tasks sleep 500 ms | not possible | 534 ms, 335 MB |
| 100,000 tasks sleep 500 ms | not possible | 974 ms, 3.3 GB |
| a message to another task and back | 2.8 to 7.0 µs | 0.34 µs |
| the same with the first task | 2.6 to 7.2 µs | 1.8 µs |
| server with 2,500 idle connections | 90 MB | 85 MB |
| server with 10,000 idle connections | stuck after about 5,500 | 335 MB |
| echo over a socket, one client | 33 to 35 µs | 41 µs |
| echo over a socket, 50 clients | 13.0 µs | 13.3 µs |
| 40 long computations | 2.26 s | 2.33 s |

One client alone is about 20% slower. A part of it was a second worker that was woken for nothing, which no longer happens. What is left has not been explained.
