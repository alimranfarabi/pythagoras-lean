/-
  The Pythagorean theorem in Lean 4, proved from the definition of length
  in an inner product space.

  Lean version:    4.36.0
  Mathlib version: v4.36.0 (rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

  Check it with `lake build` in this directory, or with
  `lean Pythagoras.lean` in a project that has Mathlib available.

  The idea in one paragraph: in an inner product space, the squared length
  of a vector `u` is the inner product of `u` with itself. So the squared
  length of `u + v` expands, by the distributive laws for inner products,
  into four terms: `⟪u, u⟫ + ⟪u, v⟫ + ⟪v, u⟫ + ⟪v, v⟫`. Saying that `u`
  and `v` are perpendicular means exactly that the two cross terms are
  zero. What survives is `⟪u, u⟫ + ⟪v, v⟫`, which is the sum of the two
  squared lengths. That is the Pythagorean theorem, and every step below
  is one of those moves, written out.
-/

import Mathlib.Analysis.InnerProductSpace.Basic

open scoped InnerProductSpace

/-- **Pythagorean theorem, vector form.**

If two vectors `u` and `v` in a real inner product space are perpendicular,
meaning their inner product is zero, then the squared length of their sum
is the sum of their squared lengths.

Geometrically, `u` and `v` are the two legs of a right triangle placed
tail to tail, and `u + v` is the hypotenuse direction, so this says
"hypotenuse squared equals leg squared plus leg squared". -/
theorem pythagoras_vectors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (h : ⟪u, v⟫_ℝ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- Step 1: expand the inner product of `u + v` with itself into four
  -- terms, using distributivity of the inner product in each argument.
  -- This is the algebraic heart of the proof, the same move as expanding
  -- `(a + b) * (a + b)` in school algebra.
  have expand :
      ⟪u + v, u + v⟫_ℝ
        = ⟪u, u⟫_ℝ + ⟪u, v⟫_ℝ + ⟪v, u⟫_ℝ + ⟪v, v⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    ring
  -- Step 2: perpendicularity is symmetric. We are given `⟪u, v⟫_ℝ = 0`,
  -- and swapping the arguments does not change a real inner product,
  -- so the other cross term `⟪v, u⟫_ℝ` is zero too.
  have h' : ⟪v, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h
  -- Step 3: squared length is self inner product. Rewrite the goal in
  -- those terms, substitute the expansion, kill the two cross terms with
  -- `h` and `h'`, and rewrite back. Nothing is left but the two legs.
  rw [← real_inner_self_eq_norm_sq, expand, h, h',
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- **Pythagorean theorem, triangle form.**

Let `p`, `q`, `r` be points of a real inner product space (the Euclidean
plane is the familiar example), with the right angle at `r`. "Right angle
at `r`" is stated as: the vectors from `r` to `p` and from `r` to `q` are
perpendicular. Then the squared distance from `p` to `q` (the hypotenuse)
equals the sum of the squared distances from `p` to `r` and from `q` to
`r` (the legs). -/
theorem pythagoras_triangle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q r : E)
    (h : ⟪p - r, q - r⟫_ℝ = 0) :
    dist p q ^ 2 = dist p r ^ 2 + dist q r ^ 2 := by
  -- Distance between two points is the length of their difference.
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  -- The hypotenuse vector `p - q` is the leg vector `p - r` plus the
  -- negated leg vector `-(q - r)`: go from `r` out to `p`, then undo
  -- the trip from `r` to `q`. Negating a vector keeps it perpendicular
  -- to `p - r`, so the vector form of the theorem applies.
  have hneg : ⟪p - r, -(q - r)⟫_ℝ = 0 := by
    rw [inner_neg_right, h, neg_zero]
  have hsum : p - q = (p - r) + (-(q - r)) := by abel
  rw [hsum, pythagoras_vectors (p - r) (-(q - r)) hneg, norm_neg]

/-- **Pythagorean theorem, coordinate form.**

If the legs of a right triangle have lengths `a` and `b`, the hypotenuse
has length `Real.sqrt (a ^ 2 + b ^ 2)`, and squaring that length gives
back `a ^ 2 + b ^ 2`. The only fact needed is that the square root of a
nonnegative number squares back to that number. -/
theorem pythagoras_coordinates (a b : ℝ) :
    (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = a ^ 2 + b ^ 2 := by
  apply Real.sq_sqrt
  positivity

/-- A sanity check with the classic 3-4-5 triangle: legs 3 and 4 give
hypotenuse 5, and indeed `5 ^ 2 = 3 ^ 2 + 4 ^ 2`. -/
example : (Real.sqrt ((3 : ℝ) ^ 2 + (4 : ℝ) ^ 2)) = 5 := by
  have h25 : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [h25]

-- Axiom check: these should list only the standard Lean axioms
-- (`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`.
#print axioms pythagoras_vectors
#print axioms pythagoras_triangle
#print axioms pythagoras_coordinates
