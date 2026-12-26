"""How a tool ends that looks for mistakes. Its last line says what it did, and one that looked at nothing has failed."""


def over(looked, wrong, line):
    """Says what is `wrong` and then `line`. True, which is a failure for `sys.exit`, for a mistake and also when `looked` is zero."""
    print("\n".join([*wrong, line]))
    if not looked: print("NOTHING WAS CHECKED")
    return bool(wrong) or not looked
