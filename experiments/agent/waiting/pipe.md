A pipeline. `./pipe WORKERS FILE`: each line of FILE is a number of milliseconds and a text, such as `120 some words`.

It has three stages that all run at the same time, with channels or queues of limited size between them:

1. One reads the lines of FILE.
2. As many as there are WORKERS each take the next line, wait that many milliseconds, which stands for the work, and make the text upper case (only
   `a` to `z` change).
3. One prints the results in the order of the lines, as `NUMBER TEXT`, where the first line has number 1. Each is printed as soon as it is there and
   all before it are printed.

- At the end it prints `N lines, B bytes`, where B counts the bytes of all texts, and exits with code 0.
- A line that does not begin with a whole number and a space is an error, found by the worker that takes it. The lines before it are finished and printed, and no line after it.
  Then the program prints `line NUMBER is bad` to standard error and exits with code 1, without waiting for work that nobody needs any more.
