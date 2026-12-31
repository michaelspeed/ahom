# Asynchronous tasks

A task that waits must not hold a thread of the system, and starting one must be cheap. There is no `async` and no `await`: a function that waits looks like any other. `scope`, `spawn`, `join`, `race`, `sleep`, `channel`, `Lock` and `Net` stay as they are. All of this is in the runtime (`compiler/rt`).

## How it works

- **A task** has a stack of its own and a small record (`Local` in `world.ah`), which generated code finds through a word that each thread has. `ahom_raw_switch` saves the registers that a call keeps, changes the stack pointer and loads the registers of the other side. It is a few instructions for each processor, in `native/raw.ah`. Windows has such a switch itself, fibers, and those also move what the system knows about the stack.
- **Workers** (`workers.ah`) are threads that run tasks, one for each processor. Each has a queue, and takes from the others when its own is empty. `spawn` only puts a small note into a queue. A task gets its stack when it starts, and the stack goes to the next task when it ends.
- **Waiting** (`task.ah`): a task puts itself into a table under the address that it waits for, looks once more whether it still has to wait, and goes back to its worker. Whoever changes something at that address wakes it. A time limit is one more place where it is listed, and so is the group that a `race` can stop.
- **Sockets and timers** (`events_*.ah`): a worker without work waits for the system, with kqueue on macOS, epoll on Linux and `WSAPoll` on Windows, until the next timer is due. If all workers are busy, they look now and then.
- **Calls that block**, such as those for files, programs and names of computers, say so, and another worker takes the place of theirs. For everything else that keeps a worker for long, such as a function in C or a long computation, there is a watcher: if tasks are waiting for a worker and one has not changed its task for 10 ms, it no longer counts, and another one starts. So a task can never keep others from running, as with threads.

## Choices

- **The first task stays on its thread**, because macOS lets only the first thread open windows. While it waits, that one thread waits.
- **Stacks** have 256 MB of addresses, as before, because the prover of the compiler needs a lot. Only pages that were touched take memory. Generated code compares the stack pointer with a limit 1 MB above the end, which leaves room for functions in C, and reports a full stack. Below that is a page that nobody can touch. When a worker has nothing to do, unused stacks give their memory back.
- **Deadlocks:** a counter knows how many tasks run or wait for the system or the time. If it reaches zero, every task waits for another one, and the program panics as before.
- **`#[every_order]`** uses the same tasks with one worker, and decides itself who goes on.

## Limits

- A task is only taken off its worker when it waits, sleeps, or asks `stopped()`. The watcher helps the others after 10 ms.
- Programs that were linked with the runtime in Rust still have a thread for each task.
