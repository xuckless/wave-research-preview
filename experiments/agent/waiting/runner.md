A program that runs other programs. `./runner MOST FILE`: each line of FILE is `NAME LIMIT PROGRAM ARGUMENTS…`, separated by single spaces, such as
`files 500 ls -a /etc`. No shell is involved.

- At most MOST programs run at once, and as many as that while enough are left. They are started in the order of the file.
- LIMIT is in milliseconds. A program that takes longer is killed.
- For each program a line is printed, and then what it wrote to standard output. If that does not end in a line end, one is added; if it wrote nothing,
  nothing is added. The line is `== NAME: exit CODE`, `== NAME: too slow` for one that was killed at its limit, without its output, or
  `== NAME: cannot start`.
- They are printed in the order of the file, each as soon as it has ended and all before it are printed.
- The last line is `G of N ended well`, where G counts those with exit code 0. The exit code is 0 if that is all of them, otherwise 1.
