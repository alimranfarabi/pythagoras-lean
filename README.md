# The Pythagorean theorem in Lean 4

A complete, machine-checked proof of the Pythagorean theorem, written so
that a reader who knows high-school geometry but no Lean can follow every
step. The proof lives in [`Pythagoras.lean`](Pythagoras.lean) and comes in
three forms: vectors, a triangle in the Euclidean plane, and coordinates.

## Versions and how to check

- Lean: 4.36.0 (see `lean-toolchain`)
- Mathlib: v4.36.0, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (see `lakefile.toml`)

With Lean and Lake installed (for example through `elan`), run:

```sh
lake exe cache get   # downloads prebuilt Mathlib, optional but fast
lake build
```

A successful build with no errors and no warnings about `sorry` means the
proof is accepted. The end of `Pythagoras.lean` also prints the axioms each
theorem depends on; the output lists only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`, which confirms there is no
hidden `sorry` and no extra assumption.

## What is being proved

The school statement: in a right triangle with legs `a` and `b` and
hypotenuse `c`, we have `a^2 + b^2 = c^2`.

Lean needs that sentence turned into precise objects. The file proves it
three ways, from most general to most concrete:

1. `pythagoras_vectors`: if two vectors `u` and `v` are perpendicular,
   then `‖u + v‖^2 = ‖u‖^2 + ‖v‖^2`. Here `‖u‖` is the length of `u`, and
   "perpendicular" is defined by the inner product being zero,
   `⟪u, v⟫_ℝ = 0`. The inner product is the algebraic gadget that measures
   how much two vectors point in the same direction; for perpendicular
   vectors that overlap is exactly zero.
2. `pythagoras_triangle`: for points `p`, `q`, `r` in a real inner product
   space (the Euclidean plane is the familiar example) with the right angle
   at `r`, `dist p q ^ 2 = dist p r ^ 2 + dist q r ^ 2`. This is the literal
   triangle statement, with distances in place of side lengths.
3. `pythagoras_coordinates`: for real numbers `a` and `b`,
   `(Real.sqrt (a^2 + b^2))^2 = a^2 + b^2`, plus a check that legs 3 and 4
   give hypotenuse 5.

## Walkthrough of the proof

The key fact is that squared length is a self inner product:
`‖u‖^2 = ⟪u, u⟫_ℝ`. Think of the inner product as a kind of multiplication
for vectors. Then the squared length of `u + v` is
`⟪u + v, u + v⟫_ℝ`, and inner products distribute over addition in each
slot, exactly like expanding `(a + b) * (a + b)` in school algebra. That
expansion is Step 1 in the code, and it produces four terms:

```text
⟪u, u⟫ + ⟪u, v⟫ + ⟪v, u⟫ + ⟪v, v⟫
```

The middle two terms are the cross terms. Perpendicularity says
`⟪u, v⟫ = 0`, and since a real inner product does not care about the
order of its arguments, `⟪v, u⟫ = 0` as well. That is Step 2. So both
cross terms vanish, and only `⟪u, u⟫ + ⟪v, v⟫` survives, which is
`‖u‖^2 + ‖v‖^2`. That is Step 3, and the theorem is proved. Notice what
made it work: the right angle is precisely the condition that kills the
cross terms. For a non-right triangle those terms are the correction that
the law of cosines keeps.

The triangle version is bookkeeping on top of the vector version. The
distance from `p` to `q` is the length of the vector `p - q`, and that
vector splits as `(p - r) + (-(q - r))`: from `r` out to `p`, then undo
the trip from `r` to `q`. Negating a vector does not change its length
and keeps it perpendicular to `p - r`, so the vector theorem applies
directly and gives the distance formula.

The coordinate version is the arithmetic shadow of the same fact: the
hypotenuse length is defined as the square root of `a^2 + b^2`, and
squaring a square root of a nonnegative number returns the number. The
3-4-5 example is checked by arithmetic.

In the Lean code, each of these moves is a named rewrite. For example
`inner_add_left` and `inner_add_right` are the distributive laws,
`real_inner_comm` is the symmetry of the inner product, and
`real_inner_self_eq_norm_sq` is "squared length equals self inner
product". The tactic `rw` means "rewrite using this fact", `ring` closes
goals that are pure algebra identities, and `positivity` proves that a
sum of squares is nonnegative.

## How Lean works, for beginners

Lean is a proof assistant: a programming language in which you can also
state mathematical claims and prove them, with the computer checking
every step.

- **Types and propositions.** Every expression in Lean has a type, such
  as `ℝ` (real numbers) or `EuclideanSpace ℝ (Fin 2)` (the plane).
  A proposition is a statement that can be true or false, and in Lean a
  proposition is itself a type: a proof of the proposition is a value
  whose type is that proposition. So `theorem pythagoras_vectors ... :
  ‖u + v‖^2 = ‖u‖^2 + ‖v‖^2` declares a value whose type is the equation,
  and supplying the proof means constructing such a value.
- **Tactics.** Writing proofs as raw values would be painful, so Lean
  provides tactics, commands like `rw`, `ring`, and `exact` that build
  the proof value step by step. You state the goal, apply a tactic, and
  Lean shows the remaining goals, like a very strict homework checker
  that never lets an unjustified step through.
- **The kernel.** Tactics are just a convenient front end. At the end,
  Lean's kernel, a small trusted core program, rechecks the finished
  proof term from scratch against the basic rules of the logic. If the
  kernel accepts it, the theorem is true relative to the stated axioms,
  no matter how the proof was found. This is why the `#print axioms`
  lines matter: they show exactly which starting assumptions were used.
- **Mathlib.** Mathlib is the large community library of formalized
  mathematics for Lean: definitions (inner product spaces, Euclidean
  space, distance) and hundreds of thousands of proved lemmas about
  them, such as the distributive laws used above. Building on Mathlib
  means the proof here starts from well-tested foundations instead of
  redefining geometry from zero.

## Where Lean is used beyond this

- **Research mathematics.** Large modern results have been formalized in
  Lean, including work around the Liquid Tensor Experiment and Fermat's
  Last Theorem, letting mathematicians verify intricate arguments with
  machine certainty and share them as checkable code.
- **Software and hardware verification.** The same machinery proves that
  programs meet their specifications: compilers, operating system
  components, cryptographic implementations, and hardware designs can be
  checked so that whole classes of bugs are ruled out, not just tested
  for.
- **Cryptography.** Formal proofs cover both the mathematics of schemes
  (for example post-quantum signature constructions) and the correctness
  of the code that implements them, where a single subtle error can break
  security.
- **AI theorem proving.** Because Lean gives an exact yes or no on every
  proof step, it is a natural training and evaluation environment for AI
  systems that search for proofs, including olympiad-level problem
  solving.
- **Teaching.** Interactive feedback turns proof writing into something
  students can experiment with: Lean points at the exact step that does
  not follow, which makes abstract logic concrete.
