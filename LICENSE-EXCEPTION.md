# TrueVM embedding exception, version 1

Copyright (C) 2026 Fox

TrueVM is free software: you can redistribute it and/or modify it under the
terms of the GNU Affero General Public License as published by the Free Software
Foundation, either version 3 of the License, or (at your option) any later
version ("the AGPL", see [LICENSE](LICENSE)), with the additional permission
below. It is granted under section 7 of the AGPL and covers every file in this
repository.

In short: changes to TrueVM stay open, the program you put it in is yours.

## 1. Words

**TrueVM** is everything in this repository, including the TrueLisp compiler,
the virtual machine, the `tvm` program and the bindings for other languages, and
any work based on them.

**Your Code** is a work that is not based on the source code of TrueVM and uses
TrueVM only through what it offers to its users: the TrueLisp language, host
functions, the bytecode format, the command line and protocols of `tvm`, the C
API and the public API of the packages for Rust, Go and other languages.
TrueLisp scripts and programs that embed TrueVM are Your Code.

A **Combined Work** is TrueVM, modified or not, linked statically or dynamically
or otherwise combined with Your Code.

## 2. Permission

You may convey a Combined Work, and let people use it over a network, under
terms of your choice, even where the AGPL alone would not allow it. Your Code
does not come under the AGPL because it is part of a Combined Work, and you need
not disclose its source. You need not provide Installation Information for a
Combined Work.

## 3. Conditions

TrueVM itself remains under the AGPL. When you convey a Combined Work:

- offer the Corresponding Source of the TrueVM in it, including every change you
  made, in one of the ways the AGPL allows. If you changed nothing, a link to the
  public source of that exact version is enough;
- keep the copyright notices of TrueVM, and say that the work contains TrueVM
  under the AGPL with this exception, with a copy of both texts or a link.

If you modified TrueVM and people use it over a network, section 13 of the AGPL
applies to TrueVM, not to Your Code.

Code added to TrueVM or copied from it is part of TrueVM, not Your Code.

## 4. Output and examples

What TrueVM makes from Your Code, such as bytecode or machine code, is yours, even
if it contains pieces that TrueVM puts into every output.

Files in directories named `examples` and `scripts`, and the code samples in the
book, may be used, copied and changed without any conditions.

## 5. Modified versions

If you modify TrueVM, you may keep this exception for your version or remove it.
