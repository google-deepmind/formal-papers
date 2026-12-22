module

public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatWeil
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

/-!
# Dlt Truncations, Valuation Discrepancies, Tie-Breaking, and Proper Shrinking

Given an $\mathbb{R}$-Weil divisor $D \in \mathrm{Div}_{\mathbb{R}}(P)$ on a point type $P$, the
coefficientwise rounding operations $\lfloor D \rfloor$, $\lceil D \rceil$, and $\{D\}$ extend
those on $\mathbb{Q}$-Weil divisors, while the dlt truncation $D^{\le 1}$ (`minOnePart`), excess
part $D - D^{\le 1}$ (`excessPart`), and reduced coefficient-one part $D^{= 1}$ (`eqOnePart`)
canonically decompose $D$ into subboundary, strictly-above-$1$, and reduced components.

For a family of divisorial valuations $e \in E$ with base discrepancies $a_0(e) \in \mathbb{R}$
and linear multiplicity functionals $\mathrm{mult}_e : \mathrm{Div}_{\mathbb{R}}(I) \to \mathbb{R}$,
we define the log discrepancy $a(e; X, \Delta) = 1 + a_0(e) - \mathrm{mult}_e(\Delta)$ together
with the regional singularity predicates `IsLogCanonicalOn` and `IsKltOn` (regional sub-lc and
sub-klt discrepancy conditions, giving regional lc and klt when $0 \le \Delta$),
`IsPltExceptional`, the canonical regional dlt predicate `IsDivisorialLogTerminalOn` (requiring
strict positivity on valuations whose center is disjoint from `sncLocus`), and the stronger legacy
predicate `IsDltOn`. Under a crepant pullback law onto a dlt blow-up $(Y, \Delta_Y^{\le 1})$, we
prove that vanishing of the excess part $\Delta_Y - \Delta_Y^{\le 1}$ characterizes log canonicity
on the base, establish smallness and vanishing of log-canonical-place exceptional divisors over a
klt base, construct rational plt tie-breaking boundary perturbations isolating a distinguished log
canonical place $e_0 \in S$, and prove proper-morphism open-neighborhood and Stein
polynomial-polyhedron shrinking for log canonical, klt, and dlt pairs.

## Main declarations

- `TauCeti.AlgebraicGeometry.RealWeilDivisor.floor`,
  `TauCeti.AlgebraicGeometry.RealWeilDivisor.roundUp`,
  `TauCeti.AlgebraicGeometry.RealWeilDivisor.fract`: coefficientwise floor, round-up, and
  fractional part of an $\mathbb{R}$-Weil divisor, compatible with $\mathbb{Z}$- and
  $\mathbb{Q}$-Weil divisor embeddings.
- `TauCeti.AlgebraicGeometry.RealWeilDivisor.minOnePart`,
  `TauCeti.AlgebraicGeometry.RealWeilDivisor.excessPart`,
  `TauCeti.AlgebraicGeometry.RealWeilDivisor.eqOnePart`: dlt truncation $D^{\le 1}$, excess part
  $D - D^{\le 1}$, and reduced coefficient-one part $D^{= 1}$, with subboundary, support,
  rationality, and boundary-subtraction characterizations.
- `TauCeti.AlgebraicGeometry.logDiscrepancy`, `TauCeti.AlgebraicGeometry.IsLogCanonicalOn`,
  `TauCeti.AlgebraicGeometry.IsKltOn`, `TauCeti.AlgebraicGeometry.IsPltExceptional`,
  `TauCeti.AlgebraicGeometry.IsDivisorialLogTerminalOn`, `TauCeti.AlgebraicGeometry.IsDltOn`:
  valuation log discrepancies and regional (sub-)lc, (sub-)klt, plt, and dlt predicates, with
  monotonicity, affine-combination, convexity, and snc-locus comparison laws.
- `TauCeti.AlgebraicGeometry.excessPart_eq_zero_iff_forall_logDiscrepancy_nonneg`,
  `TauCeti.AlgebraicGeometry.exc_eq_empty_and_excessPart_eq_zero_of_klt`: crepant dlt blow-up
  excess-vanishing characterization of log canonicity and klt smallness.
- `TauCeti.AlgebraicGeometry.exists_rat_plt_tie_breaking`: rational plt tie-breaking perturbation
  isolating a distinguished log canonical place $e_0 \in S$.
- `TauCeti.AlgebraicGeometry.exists_open_superset_isLogCanonicalOn_of_isClosedMap`,
  `TauCeti.AlgebraicGeometry.exists_open_superset_isKltOn_of_isClosedMap`,
  `TauCeti.AlgebraicGeometry.exists_open_superset_isDivisorialLogTerminalOn_of_isClosedMap`,
  `TauCeti.AlgebraicGeometry.exists_polynomialPolyhedron_isKltOn`: open-neighborhood and
  polynomial-polyhedron shrinking along closed maps.
- `TauCeti.AlgebraicGeometry.finTwoCoordMult`, `TauCeti.AlgebraicGeometry.finTwoHalfDivisor`,
  `TauCeti.AlgebraicGeometry.finTwoBoundaryOneZero`,
  `TauCeti.AlgebraicGeometry.finTwoExcessDivisor`: concrete two-component positive and negative
  singularity examples on `RealWeilDivisor (Fin 2)`.
-/

public section

namespace TauCeti.AlgebraicGeometry

/-! ### Part 1: Real Weil Divisor Rounding, Dlt Truncation, Excess Part, and Coefficient-One Part -/

namespace RealWeilDivisor

variable {P : Type*}

/-- Coefficientwise floor $\lfloor D \rfloor$ of an $\mathbb{R}$-Weil divisor. -/
@[expose]
noncomputable def floor (D : RealWeilDivisor P) : WeilDivisor P :=
  D.mapRange Int.floor Int.floor_zero

/-- Definitional unfolding of `RealWeilDivisor.floor`. -/
lemma floor_def (D : RealWeilDivisor P) : floor D = D.mapRange Int.floor Int.floor_zero := rfl

/-- Coefficientwise evaluation of `RealWeilDivisor.floor`. -/
@[simp, grind =]
lemma floor_apply (D : RealWeilDivisor P) (x : P) : D.floor x = ⌊D x⌋ := Finsupp.mapRange_apply

/-- The floor of the zero $\mathbb{R}$-Weil divisor is `0`. -/
@[simp, grind =]
lemma floor_zero : floor (0 : RealWeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- Action of `RealWeilDivisor.floor` on a single-point divisor `Finsupp.single x r`. -/
@[simp, grind =]
lemma floor_single (x : P) (r : ℝ) : floor (Finsupp.single x r) = Finsupp.single x ⌊r⌋ :=
  Finsupp.mapRange_single (hf := Int.floor_zero)

/-- Compatibility of `RealWeilDivisor.floor` with `RatWeilDivisor.floor`. -/
@[simp, grind =]
theorem floor_toRealWeilDivisor_rat (D : RatWeilDivisor P) :
    (RatWeilDivisor.toRealWeilDivisor D).floor = D.floor :=
  Finsupp.ext fun x ↦ by
    rw [floor_apply, RatWeilDivisor.toRealWeilDivisor_apply, RatWeilDivisor.floor_apply]
    exact Int.map_floor (Rat.castHom ℝ) Rat.cast_strictMono (D x)

/-- Floor of an embedded integral Weil divisor recovers the divisor. -/
@[simp, grind =]
theorem floor_toRealWeilDivisor_int (E : WeilDivisor P) :
    (WeilDivisor.toRealWeilDivisor E).floor = E :=
  Finsupp.ext fun x ↦ by
    rw [floor_apply, WeilDivisor.toRealWeilDivisor_apply, Int.floor_intCast]

/-- Translation of `RealWeilDivisor.floor` by an integral Weil divisor:
$\lfloor D + E \rfloor = \lfloor D \rfloor + E$. -/
theorem floor_add_toRealWeilDivisor (D : RealWeilDivisor P) (E : WeilDivisor P) :
    (D + WeilDivisor.toRealWeilDivisor E).floor = D.floor + E :=
  Finsupp.ext fun x ↦ by
    rw [floor_apply, FunLike.coe_add, Pi.add_apply, WeilDivisor.toRealWeilDivisor_apply,
      Int.floor_add_intCast, FunLike.coe_add, Pi.add_apply, floor_apply]

/-- Monotonicity of `RealWeilDivisor.floor`. -/
theorem floor_mono : Monotone (floor : RealWeilDivisor P → WeilDivisor P) := fun _ _ h x ↦ by
  rw [floor_apply, floor_apply]
  exact Int.floor_mono (h x)

/-- Coefficientwise round-up (ceiling) $\lceil D \rceil$ of an $\mathbb{R}$-Weil divisor. -/
@[expose]
noncomputable def roundUp (D : RealWeilDivisor P) : WeilDivisor P :=
  D.mapRange Int.ceil Int.ceil_zero

/-- Definitional unfolding of `RealWeilDivisor.roundUp`. -/
lemma roundUp_def (D : RealWeilDivisor P) : roundUp D = D.mapRange Int.ceil Int.ceil_zero := rfl

/-- Coefficientwise evaluation of `RealWeilDivisor.roundUp`. -/
@[simp, grind =]
lemma roundUp_apply (D : RealWeilDivisor P) (x : P) : D.roundUp x = ⌈D x⌉ := Finsupp.mapRange_apply

/-- The round-up of the zero $\mathbb{R}$-Weil divisor is `0`. -/
@[simp, grind =]
lemma roundUp_zero : roundUp (0 : RealWeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- Action of `RealWeilDivisor.roundUp` on a single-point divisor `Finsupp.single x r`. -/
@[simp, grind =]
lemma roundUp_single (x : P) (r : ℝ) : roundUp (Finsupp.single x r) = Finsupp.single x ⌈r⌉ :=
  Finsupp.mapRange_single (hf := Int.ceil_zero)

/-- Negation duality $\lceil -D \rceil = -\lfloor D \rfloor$ for $\mathbb{R}$-Weil divisors. -/
theorem roundUp_neg (D : RealWeilDivisor P) : (-D).roundUp = -D.floor :=
  Finsupp.ext fun x ↦ by rw [roundUp_apply, FunLike.coe_neg, Pi.neg_apply, Int.ceil_neg]; rfl

/-- Negation duality $\lfloor -D \rfloor = -\lceil D \rceil$ for $\mathbb{R}$-Weil divisors. -/
theorem floor_neg (D : RealWeilDivisor P) : (-D).floor = -D.roundUp :=
  Finsupp.ext fun x ↦ by rw [floor_apply, FunLike.coe_neg, Pi.neg_apply, Int.floor_neg]; rfl

/-- Compatibility of `RealWeilDivisor.roundUp` with `RatWeilDivisor.roundUp`. -/
@[simp, grind =]
theorem roundUp_toRealWeilDivisor_rat (D : RatWeilDivisor P) :
    (RatWeilDivisor.toRealWeilDivisor D).roundUp = D.roundUp :=
  Finsupp.ext fun x ↦ by
    rw [roundUp_apply, RatWeilDivisor.toRealWeilDivisor_apply, RatWeilDivisor.roundUp_apply]
    exact Int.map_ceil (Rat.castHom ℝ) Rat.cast_strictMono (D x)

/-- Coefficientwise fractional part $\{D\} = D - \lfloor D \rfloor$ of an
$\mathbb{R}$-Weil divisor. -/
@[expose]
noncomputable def fract (D : RealWeilDivisor P) : RealWeilDivisor P :=
  D.mapRange Int.fract Int.fract_zero

/-- Definitional unfolding of `RealWeilDivisor.fract`. -/
lemma fract_def (D : RealWeilDivisor P) : fract D = D.mapRange Int.fract Int.fract_zero := rfl

/-- Coefficientwise evaluation of `RealWeilDivisor.fract`. -/
@[simp, grind =]
lemma fract_apply (D : RealWeilDivisor P) (x : P) : D.fract x = Int.fract (D x) :=
  Finsupp.mapRange_apply

/-- The fractional part of the zero $\mathbb{R}$-Weil divisor is `0`. -/
@[simp, grind =]
lemma fract_zero : fract (0 : RealWeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- Canonical floor-fractional decomposition $\lfloor D \rfloor + \{D\} = D$ for
$\mathbb{R}$-Weil divisors. -/
theorem toRealWeilDivisor_floor_add_fract (D : RealWeilDivisor P) :
    WeilDivisor.toRealWeilDivisor D.floor + D.fract = D :=
  Finsupp.ext fun x ↦ by
    rw [FunLike.coe_add, Pi.add_apply, WeilDivisor.toRealWeilDivisor_apply, floor_apply,
      fract_apply, Int.floor_add_fract]

/-- The fractional part $\{D\}$ of any $\mathbb{R}$-Weil divisor is a boundary. -/
theorem isBoundary_fract (D : RealWeilDivisor P) : D.fract.IsBoundary := by
  rw [isBoundary_iff]; intro x; rw [fract_apply]
  exact ⟨Int.fract_nonneg (D x), (Int.fract_lt_one (D x)).le⟩

/-- The dlt truncation $D^{\le 1} = \sum_x \min(D(x), 1)\,[x]$ of an $\mathbb{R}$-Weil divisor. -/
@[expose]
noncomputable def minOnePart (D : RealWeilDivisor P) : RealWeilDivisor P :=
  D.mapRange (fun r : ℝ ↦ min r 1) (min_eq_left zero_le_one)

/-- Definitional unfolding of `RealWeilDivisor.minOnePart`. -/
lemma minOnePart_def (D : RealWeilDivisor P) :
    minOnePart D = D.mapRange (fun r : ℝ ↦ min r 1) (min_eq_left zero_le_one) := rfl

/-- Coefficientwise evaluation of `RealWeilDivisor.minOnePart`. -/
@[simp, grind =]
lemma minOnePart_apply (D : RealWeilDivisor P) (x : P) : D.minOnePart x = min (D x) 1 :=
  Finsupp.mapRange_apply

/-- The dlt truncation of the zero $\mathbb{R}$-Weil divisor is `0`. -/
@[simp, grind =]
lemma minOnePart_zero : minOnePart (0 : RealWeilDivisor P) = 0 := Finsupp.mapRange_zero

/-- Action of `RealWeilDivisor.minOnePart` on a single-point divisor `Finsupp.single x r`. -/
@[simp, grind =]
lemma minOnePart_single (x : P) (r : ℝ) :
    minOnePart (Finsupp.single x r) = Finsupp.single x (min r 1) :=
  Finsupp.mapRange_single (f := fun r : ℝ ↦ min r 1) (hf := min_eq_left zero_le_one)

/-- $D^{\le 1} = D$ if and only if $D$ is a subboundary ($D(x) \le 1$ for all $x$). -/
theorem minOnePart_eq_self_iff_isSubboundary {D : RealWeilDivisor P} :
    D.minOnePart = D ↔ D.IsSubboundary := by
  rw [Finsupp.ext_iff, isSubboundary_iff]
  refine forall_congr' fun x ↦ ?_
  rw [minOnePart_apply, min_eq_left_iff]

/-- If $D$ is effective ($0 \le D$), then its dlt truncation $D^{\le 1}$ is a boundary. -/
theorem isBoundary_minOnePart_of_nonneg {D : RealWeilDivisor P} (hD : 0 ≤ D) :
    D.minOnePart.IsBoundary := by
  rw [isBoundary_iff]; intro x; rw [minOnePart_apply]
  exact ⟨le_min (hD x) zero_le_one, min_le_right _ _⟩

/-- The excess part $D - D^{\le 1} = \sum_x \max(D(x) - 1, 0)\,[x]$ of an $\mathbb{R}$-Weil
divisor above multiplicity $1$. -/
@[expose]
noncomputable def excessPart (D : RealWeilDivisor P) : RealWeilDivisor P :=
  D - D.minOnePart

/-- Definitional unfolding of `RealWeilDivisor.excessPart`. -/
lemma excessPart_def (D : RealWeilDivisor P) : excessPart D = D - D.minOnePart := rfl

/-- Coefficientwise evaluation of `RealWeilDivisor.excessPart`. -/
@[simp, grind =]
lemma excessPart_apply (D : RealWeilDivisor P) (x : P) : D.excessPart x = D x - min (D x) 1 := by
  rw [excessPart_def, FunLike.coe_sub, Pi.sub_apply, minOnePart_apply]

/-- Canonical decomposition $D^{\le 1} + (D - D^{\le 1}) = D$. -/
@[simp, grind =]
theorem minOnePart_add_excessPart (D : RealWeilDivisor P) : D.minOnePart + D.excessPart = D :=
  add_sub_cancel _ _

/-- The excess part $D - D^{\le 1}$ of any $\mathbb{R}$-Weil divisor is effective. -/
theorem excessPart_nonneg (D : RealWeilDivisor P) : 0 ≤ D.excessPart := fun x ↦ by
  rw [FunLike.coe_zero, Pi.zero_apply, excessPart_apply, sub_nonneg]
  exact min_le_left _ _

/-- The excess part vanishes if and only if $D$ is a subboundary. -/
@[simp, grind =]
theorem excessPart_eq_zero_iff_isSubboundary {D : RealWeilDivisor P} :
    D.excessPart = 0 ↔ D.IsSubboundary := by
  rw [excessPart_def, sub_eq_zero, eq_comm, minOnePart_eq_self_iff_isSubboundary]

/-- A point $x$ lies in the support of $D - D^{\le 1}$ if and only if $1 < D(x)$. -/
@[grind =]
theorem mem_support_excessPart_iff {D : RealWeilDivisor P} {x : P} :
    x ∈ D.excessPart.support ↔ 1 < D x := by
  rw [Finsupp.mem_support_iff, excessPart_apply, sub_ne_zero]
  exact ⟨fun h ↦ by by_contra! hle; exact h (min_eq_left hle).symm,
    fun hlt ↦ by rw [min_eq_right hlt.le]; exact hlt.ne'⟩

/-- Rationality of dlt truncation and excess part: if $D_Q$ is a $\mathbb{Q}$-Weil divisor, both
$(D_Q)_{\mathbb{R}}^{\le 1}$ and its excess part descend to $\mathbb{Q}$-Weil divisors. -/
theorem exists_ratWeilDivisor_minOnePart_and_excessPart (DQ : RatWeilDivisor P) :
    ∃ truncQ excQ : RatWeilDivisor P,
      (RatWeilDivisor.toRealWeilDivisor DQ).minOnePart =
        RatWeilDivisor.toRealWeilDivisor truncQ ∧
      (RatWeilDivisor.toRealWeilDivisor DQ).excessPart =
        RatWeilDivisor.toRealWeilDivisor excQ := by
  let truncQ : RatWeilDivisor P := DQ.mapRange (fun q : ℚ ↦ min q 1) (min_eq_left zero_le_one)
  have htrunc : (RatWeilDivisor.toRealWeilDivisor DQ).minOnePart =
      RatWeilDivisor.toRealWeilDivisor truncQ := by
    apply Finsupp.ext; intro x
    rw [minOnePart_apply, RatWeilDivisor.toRealWeilDivisor_apply,
      RatWeilDivisor.toRealWeilDivisor_apply, Finsupp.mapRange_apply]
    rcases le_total (DQ x) 1 with h | h
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
    · rw [min_eq_right h, min_eq_right (by exact_mod_cast h), Rat.cast_one]
  exact ⟨truncQ, DQ - truncQ, htrunc, by rw [excessPart_def, htrunc, map_sub]⟩

/-- The reduced coefficient-one part $D^{= 1} = \sum_{D(x) = 1} [x]$ of an $\mathbb{R}$-Weil
divisor. -/
@[expose]
noncomputable def eqOnePart (D : RealWeilDivisor P) : RealWeilDivisor P :=
  D.mapRange (fun r : ℝ ↦ if r = 1 then 1 else 0) (by simp)

/-- Definitional unfolding of `RealWeilDivisor.eqOnePart`. -/
lemma eqOnePart_def (D : RealWeilDivisor P) :
    eqOnePart D = D.mapRange (fun r : ℝ ↦ if r = 1 then 1 else 0) (by simp) := rfl

/-- Coefficientwise evaluation of `RealWeilDivisor.eqOnePart`. -/
@[simp, grind =]
lemma eqOnePart_apply (D : RealWeilDivisor P) (x : P) :
    D.eqOnePart x = if D x = 1 then 1 else 0 := Finsupp.mapRange_apply

/-- The coefficient-one part $D^{= 1}$ of any $\mathbb{R}$-Weil divisor is reduced. -/
theorem isReducedDivisor_eqOnePart (D : RealWeilDivisor P) : D.eqOnePart.IsReducedDivisor := by
  rw [isReducedDivisor_iff]; intro x; rw [eqOnePart_apply]
  by_cases hx : D x = 1 <;> simp [hx]

/-- For an effective $\mathbb{R}$-Weil divisor $D$, $D^{= 1} \le D$. -/
theorem eqOnePart_le_of_nonneg {D : RealWeilDivisor P} (hD : 0 ≤ D) : D.eqOnePart ≤ D := fun x ↦ by
  rw [eqOnePart_apply]
  split_ifs with hx
  · exact hx.ge
  · exact hD x

/-- Every component of $D$ of multiplicity at least $1$ appears with coefficient $1$ in the
coefficient-one part of $D^{\le 1}$. -/
theorem eqOnePart_minOnePart_apply_of_one_le {D : RealWeilDivisor P} {x : P} (hx : 1 ≤ D x) :
    D.minOnePart.eqOnePart x = 1 := by
  rw [eqOnePart_apply, minOnePart_apply, min_eq_right hx, ite_eq_left rfl]

/-- Subtracting a reduced divisor $S \le D$ from a boundary $D$ yields a boundary $D - S$. -/
theorem isBoundary_sub_of_isReducedDivisor_le {S D : RealWeilDivisor P}
    (hS : S.IsReducedDivisor) (hD : D.IsBoundary) (hSD : S ≤ D) : (D - S).IsBoundary := by
  rw [isBoundary_iff] at hD ⊢
  rw [isReducedDivisor_iff] at hS
  intro x
  rw [FunLike.coe_sub, Pi.sub_apply]
  refine ⟨sub_nonneg.mpr (hSD x), ?_⟩
  rcases hS x with hx0 | hx1
  · rw [hx0, sub_zero]; exact (hD x).2
  · rw [hx1]; linarith [(hD x).2]

/-- If $S$ is reduced, $D$ is a boundary, and $S \le D$, then $S$ and $D - S$ have disjoint
supports. -/
theorem disjoint_support_sub_of_isReducedDivisor_le {S D : RealWeilDivisor P}
    (hS : S.IsReducedDivisor) (hD : D.IsBoundary) (hSD : S ≤ D) :
    Disjoint S.support (D - S).support := by
  rw [Finset.disjoint_left]
  rw [isBoundary_iff] at hD
  rw [isReducedDivisor_iff] at hS
  intro x hxS hxDS
  rw [Finsupp.mem_support_iff] at hxS hxDS
  rw [FunLike.coe_sub, Pi.sub_apply] at hxDS
  rcases hS x with hx0 | hx1
  · exact hxS hx0
  · have hDx : D x = 1 := le_antisymm (hD x).2 (hx1 ▸ hSD x)
    exact hxDS (by rw [hDx, hx1, sub_self])

end RealWeilDivisor

/-! ### Part 2: Valuation Log Discrepancies and Regional Singularity Predicates -/

section Discrepancy

variable {X E I : Type*}

/-- The log discrepancy $a(e; X, \Delta) = 1 + a_0(e) - \mathrm{mult}_e(\Delta)$ of a valuation
$e \in E$ with base discrepancy $a_0(e)$ and linear multiplicity functional $\mathrm{mult}_e$
against an $\mathbb{R}$-Weil divisor $\Delta$. -/
@[expose]
def logDiscrepancy (a₀ : E → ℝ) (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    (Δ : RealWeilDivisor I) (e : E) : ℝ :=
  1 + a₀ e - mult e Δ

/-- Definitional unfolding of `logDiscrepancy`. -/
lemma logDiscrepancy_def (a₀ : E → ℝ) (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    (Δ : RealWeilDivisor I) (e : E) :
    logDiscrepancy a₀ mult Δ e = 1 + a₀ e - mult e Δ := rfl

/-- At the zero boundary $\Delta = 0$, the log discrepancy is $1 + a_0(e)$. -/
@[simp, grind =]
lemma logDiscrepancy_zero (a₀ : E → ℝ) (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)) (e : E) :
    logDiscrepancy a₀ mult 0 e = 1 + a₀ e := by
  rw [logDiscrepancy_def, map_zero, sub_zero]

/-- Difference identity
$a(e; X, \Delta_1) - a(e; X, \Delta_2) = \mathrm{mult}_e(\Delta_2 - \Delta_1)$ cancelling the base
discrepancy $a_0(e)$. -/
theorem logDiscrepancy_sub_logDiscrepancy (a₀ : E → ℝ) (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    (Δ₁ Δ₂ : RealWeilDivisor I) (e : E) :
    logDiscrepancy a₀ mult Δ₁ e - logDiscrepancy a₀ mult Δ₂ e = mult e (Δ₂ - Δ₁) := by
  rw [logDiscrepancy_def, logDiscrepancy_def, map_sub]
  ring

/-- Antitonicity of log discrepancy in the boundary $\Delta$ when $\mathrm{mult}_e$ is nonnegative
on effective $\mathbb{R}$-Weil divisors. -/
theorem logDiscrepancy_anti_of_mult_nonneg (a₀ : E → ℝ) (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    {Δ₁ Δ₂ : RealWeilDivisor I} {e : E}
    (hm : ∀ D : RealWeilDivisor I, 0 ≤ D → 0 ≤ mult e D) (hΔ : Δ₁ ≤ Δ₂) :
    logDiscrepancy a₀ mult Δ₂ e ≤ logDiscrepancy a₀ mult Δ₁ e := by
  have hsub : 0 ≤ Δ₂ - Δ₁ := fun x ↦ sub_nonneg.mpr (hΔ x)
  have h0 : 0 ≤ mult e (Δ₂ - Δ₁) := hm (Δ₂ - Δ₁) hsub
  linarith [logDiscrepancy_sub_logDiscrepancy a₀ mult Δ₁ Δ₂ e]

/-- Affine-combination linearity of log discrepancy: for $t_1 + t_2 = 1$,
$a(e; X, t_1 \Delta_1 + t_2 \Delta_2) = t_1 a(e; X, \Delta_1) + t_2 a(e; X, \Delta_2)$. -/
theorem logDiscrepancy_combo (a₀ : E → ℝ) (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ))
    (Δ₁ Δ₂ : RealWeilDivisor I) {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) (e : E) :
    logDiscrepancy a₀ mult (t₁ • Δ₁ + t₂ • Δ₂) e =
      t₁ * logDiscrepancy a₀ mult Δ₁ e + t₂ * logDiscrepancy a₀ mult Δ₂ e := by
  rw [logDiscrepancy_def, logDiscrepancy_def, logDiscrepancy_def, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  calc
    1 + a₀ e - (t₁ * mult e Δ₁ + t₂ * mult e Δ₂)
      = (t₁ + t₂) * (1 + a₀ e) - (t₁ * mult e Δ₁ + t₂ * mult e Δ₂) := by rw [ht, one_mul]
    _ = t₁ * (1 + a₀ e - mult e Δ₁) + t₂ * (1 + a₀ e - mult e Δ₂) := by ring

/-- Regional log canonical (sub-lc) valuation condition on $V \subseteq X$: every valuation
$e \in S$ whose center meets $V$ has nonnegative log discrepancy $0 \le a(e; X, \Delta)$.
Note that effectiveness $0 \le \Delta$ is not bundled here, so this expresses regional sub-lc in
general and regional lc when $0 \le \Delta$ is assumed. -/
@[expose]
def IsLogCanonicalOn (S : Set E) (center : E → Set X) (a₀ : E → ℝ)
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)) (Δ : RealWeilDivisor I) (V : Set X) : Prop :=
  ∀ e ∈ S, (center e ∩ V).Nonempty → 0 ≤ logDiscrepancy a₀ mult Δ e

/-- Valuation-wise characterization of `IsLogCanonicalOn`. -/
lemma isLogCanonicalOn_iff {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X} :
    IsLogCanonicalOn S center a₀ mult Δ V ↔
      ∀ e ∈ S, (center e ∩ V).Nonempty → 0 ≤ logDiscrepancy a₀ mult Δ e := Iff.rfl

/-- Regional Kawamata log terminal (sub-klt) valuation condition on $V \subseteq X$: every
valuation $e \in S$ whose center meets $V$ has strictly positive log discrepancy
$0 < a(e; X, \Delta)$. Note that effectiveness $0 \le \Delta$ is not bundled here, so this
expresses regional sub-klt in general and regional klt when $0 \le \Delta$ is assumed. -/
@[expose]
def IsKltOn (S : Set E) (center : E → Set X) (a₀ : E → ℝ)
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)) (Δ : RealWeilDivisor I) (V : Set X) : Prop :=
  ∀ e ∈ S, (center e ∩ V).Nonempty → 0 < logDiscrepancy a₀ mult Δ e

/-- Valuation-wise characterization of `IsKltOn`. -/
lemma isKltOn_iff {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X} :
    IsKltOn S center a₀ mult Δ V ↔
      ∀ e ∈ S, (center e ∩ V).Nonempty → 0 < logDiscrepancy a₀ mult Δ e := Iff.rfl

/-- Purely log terminal (sub-plt) valuation condition relative to a set `exc` of exceptional
valuations: nonnegative log discrepancy across `S` and strictly positive log discrepancy across
`exc`. -/
@[expose]
def IsPltExceptional (S exc : Set E) (a₀ : E → ℝ)
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)) (Δ : RealWeilDivisor I) : Prop :=
  (∀ e ∈ S, 0 ≤ logDiscrepancy a₀ mult Δ e) ∧ (∀ e ∈ exc, 0 < logDiscrepancy a₀ mult Δ e)

/-- Valuation-wise characterization of `IsPltExceptional`. -/
lemma isPltExceptional_iff {S exc : Set E} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} :
    IsPltExceptional S exc a₀ mult Δ ↔
      (∀ e ∈ S, 0 ≤ logDiscrepancy a₀ mult Δ e) ∧
        (∀ e ∈ exc, 0 < logDiscrepancy a₀ mult Δ e) := Iff.rfl

/-- Canonical regional divisorial log terminality (dlt) on $V \subseteq X$ relative to the simple
normal crossing locus `sncLocus`: $\Delta$ is a boundary, $(X, \Delta)$ is log canonical on $V$,
and every valuation $e \in S$ whose center meets $V$ and is disjoint from `sncLocus` (i.e.,
contained in the non-snc locus) has strictly positive log discrepancy. -/
@[expose]
def IsDivisorialLogTerminalOn (S : Set E) (center : E → Set X) (sncLocus : Set X) (a₀ : E → ℝ)
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)) (Δ : RealWeilDivisor I) (V : Set X) : Prop :=
  Δ.IsBoundary ∧ IsLogCanonicalOn S center a₀ mult Δ V ∧
    ∀ e ∈ S, (center e ∩ V).Nonempty → Disjoint (center e) sncLocus →
      0 < logDiscrepancy a₀ mult Δ e

/-- Valuation-wise characterization of `IsDivisorialLogTerminalOn`. -/
lemma isDivisorialLogTerminalOn_iff {S : Set E} {center : E → Set X} {sncLocus : Set X}
    {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X} :
    IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V ↔
      Δ.IsBoundary ∧ IsLogCanonicalOn S center a₀ mult Δ V ∧
        ∀ e ∈ S, (center e ∩ V).Nonempty → Disjoint (center e) sncLocus →
          0 < logDiscrepancy a₀ mult Δ e := Iff.rfl

/-- Stronger legacy variant of regional dlt on $V \subseteq X$ relative to `sncLocus`: $\Delta$ is
a boundary, $(X, \Delta)$ is log canonical on $V$, and every valuation $e \in S$ whose center
meets $V$ without being contained in `sncLocus` has strictly positive log discrepancy.

Prefer `IsDivisorialLogTerminalOn` for standard birational-geometry dlt pairs (where a reduced
boundary component may meet both `sncLocus` and its complement); `IsDltOn` implies
`IsDivisorialLogTerminalOn` and coincides with it when every center in `S` has at most one point
(see `isDivisorialLogTerminalOn_iff_isDltOn_of_subsingleton`). -/
@[expose]
def IsDltOn (S : Set E) (center : E → Set X) (sncLocus : Set X) (a₀ : E → ℝ)
    (mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)) (Δ : RealWeilDivisor I) (V : Set X) : Prop :=
  Δ.IsBoundary ∧ IsLogCanonicalOn S center a₀ mult Δ V ∧
    ∀ e ∈ S, (center e ∩ V).Nonempty → ¬ (center e ⊆ sncLocus) → 0 < logDiscrepancy a₀ mult Δ e

/-- Valuation-wise characterization of `IsDltOn`. -/
lemma isDltOn_iff {S : Set E} {center : E → Set X} {sncLocus : Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X} :
    IsDltOn S center sncLocus a₀ mult Δ V ↔
      Δ.IsBoundary ∧ IsLogCanonicalOn S center a₀ mult Δ V ∧
        ∀ e ∈ S, (center e ∩ V).Nonempty → ¬ (center e ⊆ sncLocus) →
          0 < logDiscrepancy a₀ mult Δ e := Iff.rfl

/-- Every klt pair on $V$ is log canonical on $V$. -/
theorem IsKltOn.isLogCanonicalOn {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X}
    (h : IsKltOn S center a₀ mult Δ V) :
    IsLogCanonicalOn S center a₀ mult Δ V :=
  fun e he hne ↦ (h e he hne).le

/-- Subset monotonicity of `IsLogCanonicalOn` in the region $V \subseteq X$. -/
theorem IsLogCanonicalOn.mono_set {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V₁ V₂ : Set X}
    (h : IsLogCanonicalOn S center a₀ mult Δ V₂) (hV : V₁ ⊆ V₂) :
    IsLogCanonicalOn S center a₀ mult Δ V₁ :=
  fun e he hne ↦ h e he (hne.mono (Set.inter_subset_inter_right _ hV))

/-- Subset monotonicity of `IsLogCanonicalOn` in the valuation set $S \subseteq E$. -/
theorem IsLogCanonicalOn.mono_valuations {S₁ S₂ : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X}
    (h : IsLogCanonicalOn S₂ center a₀ mult Δ V) (hS : S₁ ⊆ S₂) :
    IsLogCanonicalOn S₁ center a₀ mult Δ V :=
  fun e he hne ↦ h e (hS he) hne

/-- Subset monotonicity of `IsKltOn` in the region $V \subseteq X$. -/
theorem IsKltOn.mono_set {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V₁ V₂ : Set X}
    (h : IsKltOn S center a₀ mult Δ V₂) (hV : V₁ ⊆ V₂) :
    IsKltOn S center a₀ mult Δ V₁ :=
  fun e he hne ↦ h e he (hne.mono (Set.inter_subset_inter_right _ hV))

/-- Subset monotonicity of `IsKltOn` in the valuation set $S \subseteq E$. -/
theorem IsKltOn.mono_valuations {S₁ S₂ : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X}
    (h : IsKltOn S₂ center a₀ mult Δ V) (hS : S₁ ⊆ S₂) :
    IsKltOn S₁ center a₀ mult Δ V :=
  fun e he hne ↦ h e (hS he) hne

/-- Convexity of `IsLogCanonicalOn` in the divisor $\Delta$. -/
theorem IsLogCanonicalOn.combo {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ₁ Δ₂ : RealWeilDivisor I} {V : Set X}
    (h₁ : IsLogCanonicalOn S center a₀ mult Δ₁ V)
    (h₂ : IsLogCanonicalOn S center a₀ mult Δ₂ V)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    IsLogCanonicalOn S center a₀ mult (t₁ • Δ₁ + t₂ • Δ₂) V := fun e he hne ↦ by
  rw [logDiscrepancy_combo a₀ mult Δ₁ Δ₂ ht e]
  exact add_nonneg (mul_nonneg ht₁ (h₁ e he hne)) (mul_nonneg ht₂ (h₂ e he hne))

/-- Convexity of `IsKltOn` in the divisor $\Delta$: a convex combination of an lc divisor and a
klt divisor with positive weight on the klt summand is klt (and in particular a convex combination
of two klt divisors is klt). -/
theorem IsKltOn.combo {S : Set E} {center : E → Set X} {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ₁ Δ₂ : RealWeilDivisor I} {V : Set X}
    (h₁ : IsLogCanonicalOn S center a₀ mult Δ₁ V)
    (h₂ : IsKltOn S center a₀ mult Δ₂ V)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 < t₂) (ht : t₁ + t₂ = 1) :
    IsKltOn S center a₀ mult (t₁ • Δ₁ + t₂ • Δ₂) V := fun e he hne ↦ by
  rw [logDiscrepancy_combo a₀ mult Δ₁ Δ₂ ht e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht₁ (h₁ e he hne)) (mul_pos ht₂ (h₂ e he hne))

/-- Every divisorially log terminal pair on $V$ is log canonical on $V$. -/
theorem IsDivisorialLogTerminalOn.isLogCanonicalOn {S : Set E} {center : E → Set X}
    {sncLocus : Set X} {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)}
    {Δ : RealWeilDivisor I} {V : Set X}
    (h : IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V) :
    IsLogCanonicalOn S center a₀ mult Δ V :=
  h.2.1

/-- Any klt pair on $V$ whose divisor $\Delta$ is a boundary is divisorially log terminal on $V$
relative to any snc locus. -/
theorem IsKltOn.isDivisorialLogTerminalOn {S : Set E} {center : E → Set X} {sncLocus : Set X}
    {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X}
    (hklt : IsKltOn S center a₀ mult Δ V) (hΔ : Δ.IsBoundary) :
    IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V :=
  ⟨hΔ, hklt.isLogCanonicalOn, fun e he hne _ ↦ hklt e he hne⟩

/-- Subset monotonicity of `IsDivisorialLogTerminalOn` in the region $V \subseteq X$. -/
theorem IsDivisorialLogTerminalOn.mono_set {S : Set E} {center : E → Set X} {sncLocus : Set X}
    {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I}
    {V₁ V₂ : Set X} (h : IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V₂)
    (hV : V₁ ⊆ V₂) :
    IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V₁ :=
  ⟨h.1, h.2.1.mono_set hV,
    fun e he hne hdisj ↦ h.2.2 e he (hne.mono (Set.inter_subset_inter_right _ hV)) hdisj⟩

/-- Subset monotonicity of `IsDivisorialLogTerminalOn` in the valuation set $S \subseteq E$. -/
theorem IsDivisorialLogTerminalOn.mono_valuations {S₁ S₂ : Set E} {center : E → Set X}
    {sncLocus : Set X} {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)}
    {Δ : RealWeilDivisor I} {V : Set X}
    (h : IsDivisorialLogTerminalOn S₂ center sncLocus a₀ mult Δ V) (hS : S₁ ⊆ S₂) :
    IsDivisorialLogTerminalOn S₁ center sncLocus a₀ mult Δ V :=
  ⟨h.1, h.2.1.mono_valuations hS, fun e he hne hdisj ↦ h.2.2 e (hS he) hne hdisj⟩

/-- Enlarging `sncLocus` preserves `IsDivisorialLogTerminalOn`. -/
theorem IsDivisorialLogTerminalOn.mono_sncLocus {S : Set E} {center : E → Set X}
    {sncLocus₁ sncLocus₂ : Set X} {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)}
    {Δ : RealWeilDivisor I} {V : Set X}
    (h : IsDivisorialLogTerminalOn S center sncLocus₁ a₀ mult Δ V)
    (hsnc : sncLocus₁ ⊆ sncLocus₂) :
    IsDivisorialLogTerminalOn S center sncLocus₂ a₀ mult Δ V :=
  ⟨h.1, h.2.1, fun e he hne hdisj ↦ h.2.2 e he hne (hdisj.mono_right hsnc)⟩

/-- A divisorially log terminal pair on $V$ is klt on $V$ whenever every valuation in $S$ whose
center meets both $V$ and `sncLocus` already has strictly positive log discrepancy (for instance
when $\lfloor \Delta \rfloor = 0$ on the snc locus). -/
theorem IsDivisorialLogTerminalOn.isKltOn_of_sncLocus {S : Set E} {center : E → Set X}
    {sncLocus : Set X} {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)}
    {Δ : RealWeilDivisor I} {V : Set X}
    (hdlt : IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V)
    (hsnc : ∀ e ∈ S, (center e ∩ V).Nonempty → (center e ∩ sncLocus).Nonempty →
      0 < logDiscrepancy a₀ mult Δ e) :
    IsKltOn S center a₀ mult Δ V := fun e he hne ↦ by
  by_cases hinter : (center e ∩ sncLocus).Nonempty
  · exact hsnc e he hne hinter
  · exact hdlt.2.2 e he hne (Set.disjoint_left.mpr fun x hxc hxs ↦ hinter ⟨x, hxc, hxs⟩)

/-- The stronger legacy predicate `IsDltOn` implies the canonical `IsDivisorialLogTerminalOn`. -/
theorem IsDltOn.isDivisorialLogTerminalOn {S : Set E} {center : E → Set X} {sncLocus : Set X}
    {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X}
    (h : IsDltOn S center sncLocus a₀ mult Δ V) :
    IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V :=
  ⟨h.1, h.2.1, fun e he hne hdisj ↦ h.2.2 e he hne fun hsub ↦ by
    obtain ⟨x, hxc, -⟩ := hne
    exact Set.disjoint_left.mp hdisj hxc (hsub hxc)⟩

/-- When every valuation center in `S` has at most one point, the canonical predicate
`IsDivisorialLogTerminalOn` coincides with `IsDltOn`. -/
theorem isDivisorialLogTerminalOn_iff_isDltOn_of_subsingleton {S : Set E} {center : E → Set X}
    {sncLocus : Set X} {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)}
    {Δ : RealWeilDivisor I} {V : Set X} (hsub : ∀ e ∈ S, (center e).Subsingleton) :
    IsDivisorialLogTerminalOn S center sncLocus a₀ mult Δ V ↔
      IsDltOn S center sncLocus a₀ mult Δ V := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun e he hne hnot ↦ h.2.2 e he hne ?_⟩,
    IsDltOn.isDivisorialLogTerminalOn⟩
  exact Set.disjoint_left.mpr fun x hxc hxs ↦ hnot fun y hyc ↦ by
    rw [← hsub e he hxc hyc]
    exact hxs

/-- Legacy companion to `IsDivisorialLogTerminalOn.isKltOn_of_sncLocus` for `IsDltOn`: a pair
satisfying `IsDltOn` on $V$ is klt on $V$ whenever every valuation in $S$ whose center lies inside
`sncLocus` and meets $V$ already has strictly positive log discrepancy. -/
theorem IsDltOn.isKltOn_of_sncLocus {S : Set E} {center : E → Set X} {sncLocus : Set X}
    {a₀ : E → ℝ} {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {V : Set X}
    (hdlt : IsDltOn S center sncLocus a₀ mult Δ V)
    (hsnc : ∀ e ∈ S, (center e ∩ V).Nonempty → center e ⊆ sncLocus →
      0 < logDiscrepancy a₀ mult Δ e) :
    IsKltOn S center a₀ mult Δ V := fun e he hne ↦ by
  by_cases hsub : center e ⊆ sncLocus
  · exact hsnc e he hne hsub
  · exact hdlt.2.2 e he hne hsub

end Discrepancy

/-! ### Part 3: Crepant Dlt Blow-Up Excess Criterion, Smallness, Plt Tie-Breaking, and Shrinking -/

/-- **Crepant dlt blow-up excess criterion for log canonicity.** Suppose the crepant pullback law
$a(e; X, \Delta) = a(e; Y, \Delta_Y^{\le 1}) - \mathrm{mult}_{Y, e}(\Delta_Y - \Delta_Y^{\le 1})$
holds across $S$, $(Y, \Delta_Y^{\le 1})$ is log canonical across $S$, and every prime component in
the support of the excess part $\Delta_Y - \Delta_Y^{\le 1}$ is realized by an exceptional
valuation $e \in \mathrm{exc} \subseteq S$ with $a(e; Y, \Delta_Y^{\le 1}) = 0$ and valuation
multiplicity equal to its coefficient in $\Delta_Y - \Delta_Y^{\le 1}$. Then the excess part
$\Delta_Y - \Delta_Y^{\le 1}$ vanishes if and only if $(X, \Delta)$ has nonnegative log
discrepancies across all of $S$. -/
theorem excessPart_eq_zero_iff_forall_logDiscrepancy_nonneg {E I J : Type*}
    {S exc : Set E} {aX aY : E → ℝ}
    {multX : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {multY : E → (RealWeilDivisor J →ₗ[ℝ] ℝ)}
    {Δ : RealWeilDivisor I} {ΔY : RealWeilDivisor J} {idx : E → J}
    (hcrep : ∀ e ∈ S, logDiscrepancy aX multX Δ e =
      logDiscrepancy aY multY ΔY.minOnePart e - multY e ΔY.excessPart)
    (hlcY : ∀ e ∈ S, 0 ≤ logDiscrepancy aY multY ΔY.minOnePart e)
    (hexc : exc ⊆ S)
    (hexc_val : ∀ e ∈ exc, logDiscrepancy aY multY ΔY.minOnePart e = 0 ∧
      multY e ΔY.excessPart = ΔY.excessPart (idx e))
    (hsupp : ∀ j ∈ ΔY.excessPart.support, ∃ e ∈ exc, idx e = j) :
    ΔY.excessPart = 0 ↔ ∀ e ∈ S, 0 ≤ logDiscrepancy aX multX Δ e := by
  constructor
  · intro h0 e he
    rw [hcrep e he, h0, map_zero, sub_zero]
    exact hlcY e he
  · intro hnonneg
    by_contra hne
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    obtain ⟨e, he_exc, rfl⟩ := hsupp j hj
    have heS : e ∈ S := hexc he_exc
    have haX : 0 ≤ logDiscrepancy aX multX Δ e := hnonneg e heS
    have hce := hcrep e heS
    obtain ⟨haY0, hme⟩ := hexc_val e he_exc
    have hex_nonpos : ΔY.excessPart (idx e) ≤ 0 := by linarith
    have hex_nonneg : 0 ≤ ΔY.excessPart (idx e) := ΔY.excessPart_nonneg (idx e)
    exact Finsupp.mem_support_iff.mp hj (le_antisymm hex_nonpos hex_nonneg)

/-- **Smallness of crepant dlt blow-ups over a klt base.** Under the crepant pullback law, if
$(X, \Delta)$ has strictly positive log discrepancies across $S$, then no exceptional valuation
$e \in \mathrm{exc} \subseteq S$ can have $a(e; Y, \Delta_Y^{\le 1}) = 0$ with nonnegative excess
multiplicity: hence $\mathrm{exc} = \emptyset$, the excess part $\Delta_Y - \Delta_Y^{\le 1}$
vanishes, and $(Y, \Delta_Y^{\le 1})$ has strictly positive log discrepancies across $S$. -/
theorem exc_eq_empty_and_excessPart_eq_zero_of_klt {E I J : Type*}
    {S exc : Set E} {aX aY : E → ℝ}
    {multX : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {multY : E → (RealWeilDivisor J →ₗ[ℝ] ℝ)}
    {Δ : RealWeilDivisor I} {ΔY : RealWeilDivisor J} {idx : E → J}
    (hcrep : ∀ e ∈ S, logDiscrepancy aX multX Δ e =
      logDiscrepancy aY multY ΔY.minOnePart e - multY e ΔY.excessPart)
    (hklt : ∀ e ∈ S, 0 < logDiscrepancy aX multX Δ e)
    (hexc : exc ⊆ S)
    (hexc_val : ∀ e ∈ exc, logDiscrepancy aY multY ΔY.minOnePart e = 0 ∧
      0 ≤ multY e ΔY.excessPart)
    (hsupp : ∀ j ∈ ΔY.excessPart.support, ∃ e ∈ exc, idx e = j) :
    exc = ∅ ∧ ΔY.excessPart = 0 ∧ ∀ e ∈ S, 0 < logDiscrepancy aY multY ΔY.minOnePart e := by
  have hexc_empty : exc = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
    have heS : e ∈ S := hexc he
    have haX : 0 < logDiscrepancy aX multX Δ e := hklt e heS
    have hce := hcrep e heS
    obtain ⟨haY0, hme⟩ := hexc_val e he
    linarith
  have hexc_zero : ΔY.excessPart = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    obtain ⟨e, he, -⟩ := hsupp j hj
    rw [hexc_empty] at he
    exact he
  refine ⟨hexc_empty, hexc_zero, fun e he ↦ ?_⟩
  have haX := hklt e he
  have hce := hcrep e he
  rw [hexc_zero, map_zero, sub_zero] at hce
  linarith

/-- **Rational plt tie-breaking perturbation.** Given a finite set $S$ of valuations with a
distinguished log canonical place $e_0 \in S$ of a $\mathbb{Q}$-boundary $\Delta_0$ and a
$\mathbb{Q}$-Weil tie-breaking divisor $P$ supported on components $j$ with $0 < \Delta_0(j) < 1$
such that $\mathrm{mult}_{e_0}(P) = 0$ and $\mathrm{mult}_e(P) > 0$ for every $e \in S \setminus
\{e_0\}$, there exists a $\mathbb{Q}$-Weil divisor $\Theta_Q$ whose real embedding is a boundary,
satisfies `IsPltExceptional` on $(S, S \setminus \{e_0\})$, and isolates $e_0$ as the unique
log canonical place in $S$ ($a(e; X, \Theta_Q) = 0 \iff e = e_0$ for $e \in S$). -/
theorem exists_rat_plt_tie_breaking {E J : Type*}
    {S : Finset E} {e₀ : E} (he₀ : e₀ ∈ S)
    {a₀ : E → ℝ} {mult : E → (RealWeilDivisor J →ₗ[ℝ] ℝ)}
    {Δ₀ P : RatWeilDivisor J}
    (hΔ₀ : Δ₀.IsBoundary)
    (hlc : ∀ e ∈ S, e ≠ e₀ →
      0 ≤ logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor Δ₀) e)
    (he₀_zero : logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor Δ₀) e₀ = 0)
    (hm_zero : mult e₀ (RatWeilDivisor.toRealWeilDivisor P) = 0)
    (hm_pos : ∀ e ∈ S, e ≠ e₀ → 0 < mult e (RatWeilDivisor.toRealWeilDivisor P))
    (hsupp : ∀ j ∈ P.support, 0 < Δ₀ j ∧ Δ₀ j < 1) :
    ∃ ΘQ : RatWeilDivisor J,
      (RatWeilDivisor.toRealWeilDivisor ΘQ).IsBoundary ∧
      IsPltExceptional (S : Set E) ((S : Set E) \ {e₀}) a₀ mult
        (RatWeilDivisor.toRealWeilDivisor ΘQ) ∧
      logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor ΘQ) e₀ = 0 ∧
      {e ∈ (S : Set E) |
        logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor ΘQ) e = 0} = {e₀} := by
  classical
  have hex_t : ∃ t : ℚ, 0 < t ∧ ∀ j ∈ P.support, 0 ≤ Δ₀ j - t * P j ∧ Δ₀ j - t * P j ≤ 1 := by
    rcases P.support.eq_empty_or_nonempty with hPe | hPne
    · exact ⟨1, zero_lt_one, fun j hj ↦ False.elim (Finset.notMem_empty j (hPe ▸ hj))⟩
    · let bound : J → ℚ := fun j ↦ min (Δ₀ j) (1 - Δ₀ j) / |P j|
      let t : ℚ := P.support.inf' hPne bound
      have ht_pos : 0 < t := by
        rw [Finset.lt_inf'_iff]
        intro j hj
        have hPj_ne : P j ≠ 0 := Finsupp.mem_support_iff.mp hj
        obtain ⟨h0, h1⟩ := hsupp j hj
        exact div_pos (lt_min h0 (sub_pos.mpr h1)) (abs_pos.mpr hPj_ne)
      refine ⟨t, ht_pos, fun j hj ↦ ?_⟩
      have habs_pos : 0 < |P j| := abs_pos.mpr (Finsupp.mem_support_iff.mp hj)
      have htle : t * |P j| ≤ min (Δ₀ j) (1 - Δ₀ j) :=
        (le_div_iff₀ habs_pos).mp (Finset.inf'_le bound hj)
      have h1 : t * P j ≤ t * |P j| :=
        mul_le_mul_of_nonneg_left (le_abs_self (P j)) ht_pos.le
      have h2 : -(t * |P j|) ≤ t * P j := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (P j)) ht_pos.le
        linarith
      exact ⟨by linarith [min_le_left (Δ₀ j) (1 - Δ₀ j)],
        by linarith [min_le_right (Δ₀ j) (1 - Δ₀ j)]⟩
  obtain ⟨t, ht_pos, ht_bdy⟩ := hex_t
  let ΘQ : RatWeilDivisor J := Δ₀ - t • P
  have hΘ_real : RatWeilDivisor.toRealWeilDivisor ΘQ =
      RatWeilDivisor.toRealWeilDivisor Δ₀ - (t : ℝ) • RatWeilDivisor.toRealWeilDivisor P := by
    apply Finsupp.ext; intro j
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RatWeilDivisor.toRealWeilDivisor_apply, RatWeilDivisor.toRealWeilDivisor_apply,
      RatWeilDivisor.toRealWeilDivisor_apply]
    simp only [ΘQ, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Rat.cast_sub, Rat.cast_mul]
  have hΘ_bdy : ΘQ.IsBoundary := by
    rw [RatWeilDivisor.isBoundary_iff] at hΔ₀ ⊢
    intro j
    simp only [ΘQ, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ P.support
    · exact ht_bdy j hj
    · rw [Finsupp.notMem_support_iff.mp hj, mul_zero, sub_zero]
      exact hΔ₀ j
  have hlog : ∀ e : E, logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor ΘQ) e =
      logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor Δ₀) e +
        (t : ℝ) * mult e (RatWeilDivisor.toRealWeilDivisor P) := by
    intro e
    rw [hΘ_real, logDiscrepancy_def, logDiscrepancy_def, map_sub, map_smul, smul_eq_mul]
    ring
  have htR : (0 : ℝ) < (t : ℝ) := Rat.cast_pos.mpr ht_pos
  have he₀_eq : logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor ΘQ) e₀ = 0 := by
    rw [hlog e₀, he₀_zero, hm_zero, mul_zero, add_zero]
  have hstrict : ∀ e ∈ S, e ≠ e₀ →
      0 < logDiscrepancy a₀ mult (RatWeilDivisor.toRealWeilDivisor ΘQ) e := by
    intro e heS hee₀
    rw [hlog e]
    have h1 := hlc e heS hee₀
    have h2 : 0 < (t : ℝ) * mult e (RatWeilDivisor.toRealWeilDivisor P) :=
      mul_pos htR (hm_pos e heS hee₀)
    linarith
  refine ⟨ΘQ, RealWeilDivisor.isBoundary_toRealWeilDivisor_iff.mpr hΘ_bdy, ⟨?_, ?_⟩, he₀_eq, ?_⟩
  · intro e heS
    have heS' : e ∈ S := Finset.mem_coe.mp heS
    by_cases hee₀ : e = e₀
    · subst hee₀; exact he₀_eq.ge
    · exact (hstrict e heS' hee₀).le
  · intro e ⟨heS, hee₀⟩
    exact hstrict e (Finset.mem_coe.mp heS) (Set.notMem_singleton_iff.mp hee₀)
  · ext e
    simp only [Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨heS, h0⟩
      by_contra hee₀
      exact (hstrict e heS hee₀).ne' h0
    · rintro rfl
      exact ⟨he₀, he₀_eq⟩

section Shrinking

variable {X Y E I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Helper constructing the open complement of images of closed valuation centers failing a
pointwise predicate `P`. -/
private lemma exists_open_superset_forall_of_isClosedMap
    {f : X → Y} (hf : IsClosedMap f) {S : Finset E} {center : E → Set X}
    (hclosed : ∀ e ∈ S, IsClosed (center e)) {P : E → Prop} {W : Set Y}
    (hW : ∀ e ∈ (S : Set E), (center e ∩ f ⁻¹' W).Nonempty → P e) :
    ∃ U : Set Y, IsOpen U ∧ W ⊆ U ∧
      ∀ e ∈ (S : Set E), (center e ∩ f ⁻¹' U).Nonempty → P e := by
  classical
  let bad : Finset E := S.filter fun e ↦ ¬ P e
  let U : Set Y := (⋃ e ∈ bad, f '' center e)ᶜ
  have hU_open : IsOpen U := by
    rw [isOpen_compl_iff]
    exact bad.finite_toSet.isClosed_biUnion fun e he ↦
      hf (center e) (hclosed e (Finset.mem_of_mem_filter e he))
  have hWU : W ⊆ U := by
    intro y hyW hbad
    rw [Set.mem_iUnion₂] at hbad
    obtain ⟨e, he_bad, x, hx_c, rfl⟩ := hbad
    have heS : e ∈ S := Finset.mem_of_mem_filter e he_bad
    exact (Finset.mem_filter.mp he_bad).2 (hW e heS ⟨x, hx_c, hyW⟩)
  refine ⟨U, hU_open, hWU, fun e heS hne ↦ ?_⟩
  by_contra hnotP
  obtain ⟨x, hx_c, hx_U⟩ := hne
  have he_bad : e ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp heS, hnotP⟩
  exact hx_U (Set.mem_iUnion₂.mpr ⟨e, he_bad, x, hx_c, rfl⟩)

/-- **Open-neighborhood shrinking of log canonicity along a closed map.** Let $f : X \to Y$ be a
closed map (for instance a proper morphism into a locally compact Hausdorff analytic space) and
$S$ be a finite set of valuations with closed centers on $X$. If $(X, \Delta)$ is log canonical on
$f^{-1}(W)$ for $W \subseteq Y$, then $W$ admits an open neighborhood $U \subseteq Y$ such that
$(X, \Delta)$ remains log canonical on $f^{-1}(U)$. -/
theorem exists_open_superset_isLogCanonicalOn_of_isClosedMap
    {f : X → Y} (hf : IsClosedMap f) {S : Finset E} {center : E → Set X}
    (hclosed : ∀ e ∈ S, IsClosed (center e)) {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {W : Set Y}
    (hlc : IsLogCanonicalOn (S : Set E) center a₀ mult Δ (f ⁻¹' W)) :
    ∃ U : Set Y, IsOpen U ∧ W ⊆ U ∧
      IsLogCanonicalOn (S : Set E) center a₀ mult Δ (f ⁻¹' U) :=
  exists_open_superset_forall_of_isClosedMap hf hclosed hlc

/-- **Open-neighborhood shrinking of klt singularities along a closed map.** Let $f : X \to Y$ be
a closed map and $S$ be a finite set of valuations with closed centers on $X$. If $(X, \Delta)$ is
klt on $f^{-1}(W)$ for $W \subseteq Y$, then $W$ admits an open neighborhood $U \subseteq Y$ such
that $(X, \Delta)$ remains klt on $f^{-1}(U)$. -/
theorem exists_open_superset_isKltOn_of_isClosedMap
    {f : X → Y} (hf : IsClosedMap f) {S : Finset E} {center : E → Set X}
    (hclosed : ∀ e ∈ S, IsClosed (center e)) {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {W : Set Y}
    (hklt : IsKltOn (S : Set E) center a₀ mult Δ (f ⁻¹' W)) :
    ∃ U : Set Y, IsOpen U ∧ W ⊆ U ∧
      IsKltOn (S : Set E) center a₀ mult Δ (f ⁻¹' U) :=
  exists_open_superset_forall_of_isClosedMap hf hclosed hklt

/-- **Open-neighborhood shrinking of dlt singularities along a closed map.** Let $f : X \to Y$ be
a closed map and $S$ be a finite set of valuations with closed centers on $X$. If $(X, \Delta)$
is divisorially log terminal on $f^{-1}(W)$ relative to `sncLocus`, then $W$ admits an open
neighborhood $U \subseteq Y$ such that $(X, \Delta)$ remains divisorially log terminal on
$f^{-1}(U)$ relative to `sncLocus`. -/
theorem exists_open_superset_isDivisorialLogTerminalOn_of_isClosedMap
    {f : X → Y} (hf : IsClosedMap f) {S : Finset E} {center : E → Set X} {sncLocus : Set X}
    (hclosed : ∀ e ∈ S, IsClosed (center e)) {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {W : Set Y}
    (hdlt : IsDivisorialLogTerminalOn (S : Set E) center sncLocus a₀ mult Δ (f ⁻¹' W)) :
    ∃ U : Set Y, IsOpen U ∧ W ⊆ U ∧
      IsDivisorialLogTerminalOn (S : Set E) center sncLocus a₀ mult Δ (f ⁻¹' U) := by
  obtain ⟨U, hU_open, hWU, hU⟩ :=
    exists_open_superset_forall_of_isClosedMap hf hclosed
      (P := fun e ↦ 0 ≤ logDiscrepancy a₀ mult Δ e ∧
        (Disjoint (center e) sncLocus → 0 < logDiscrepancy a₀ mult Δ e))
      (fun e he hne ↦ ⟨hdlt.2.1 e he hne, hdlt.2.2 e he hne⟩)
  exact ⟨U, hU_open, hWU, hdlt.1, fun e he hne ↦ (hU e he hne).1,
    fun e he hne ↦ (hU e he hne).2⟩

end Shrinking

/-- **Stein polynomial-polyhedron shrinking for klt pairs.** Let $f : X \to \mathbb{C}^\iota$ be a
closed map with $\iota$ finite and $K \subseteq \mathbb{C}^\iota$ be a compact polynomially convex
set. If $(X, \Delta)$ is klt on $f^{-1}(K)$ with respect to a finite set $S$ of valuations having
closed centers, then there exist $R > 0$ and a finite family $s$ of polynomials such that $K$ lies
in the Stein open interior of `polynomialPolyhedron R s` and $(X, \Delta)$ remains klt over both
`polynomialPolyhedron R s` and `interior (polynomialPolyhedron R s)`. -/
theorem exists_polynomialPolyhedron_isKltOn {X E I ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : X → (ι → ℂ)} (hf : IsClosedMap f) {S : Finset E} {center : E → Set X}
    (hclosed : ∀ e ∈ S, IsClosed (center e)) {a₀ : E → ℝ}
    {mult : E → (RealWeilDivisor I →ₗ[ℝ] ℝ)} {Δ : RealWeilDivisor I} {K : Set (ι → ℂ)}
    (hKc : IsPolynomiallyConvex K) (hK : IsCompact K)
    (hklt : IsKltOn (S : Set E) center a₀ mult Δ (f ⁻¹' K)) :
    ∃ (R : ℝ) (s : Finset (MvPolynomial ι ℂ)), 0 < R ∧
      K ⊆ interior (polynomialPolyhedron R s) ∧
      IsKltOn (S : Set E) center a₀ mult Δ (f ⁻¹' polynomialPolyhedron R s) ∧
      IsKltOn (S : Set E) center a₀ mult Δ (f ⁻¹' interior (polynomialPolyhedron R s)) := by
  obtain ⟨U, hU_open, hKU, hkltU⟩ :=
    exists_open_superset_isKltOn_of_isClosedMap hf hclosed hklt
  obtain ⟨R, s, hR, hKint, hPU⟩ :=
    hKc.exists_subset_interior_polynomialPolyhedron hK hU_open hKU
  have hkltP : IsKltOn (S : Set E) center a₀ mult Δ (f ⁻¹' polynomialPolyhedron R s) :=
    hkltU.mono_set (Set.preimage_mono hPU)
  exact ⟨R, s, hR, hKint, hkltP, hkltP.mono_set (Set.preimage_mono interior_subset)⟩

/-! ### Part 4: Concrete Nontrivial Singularity Witnesses on `RealWeilDivisor (Fin 2)` -/

section Witnesses

/-- `RealWeilDivisor (Fin 2)` is nontrivial. -/
scoped instance instNontrivialRealWeilDivisorFinTwo : Nontrivial (RealWeilDivisor (Fin 2)) :=
  ⟨⟨Finsupp.single 0 1, 0, Finsupp.single_ne_zero.mpr one_ne_zero⟩⟩

/-- Coordinate multiplicity functional evaluating a divisor in `RealWeilDivisor (Fin 2)` at
component `e : Fin 2`. -/
@[expose]
noncomputable def finTwoCoordMult (e : Fin 2) : RealWeilDivisor (Fin 2) →ₗ[ℝ] ℝ :=
  FunLike.evalLinearMap ℝ (RealWeilDivisor (Fin 2)) e

/-- Definitional unfolding of `finTwoCoordMult`. -/
lemma finTwoCoordMult_def (e : Fin 2) :
    finTwoCoordMult e = FunLike.evalLinearMap ℝ (RealWeilDivisor (Fin 2)) e := rfl

/-- Evaluation of `finTwoCoordMult` on a divisor in `RealWeilDivisor (Fin 2)`. -/
@[simp, grind =]
lemma finTwoCoordMult_apply (e : Fin 2) (Δ : RealWeilDivisor (Fin 2)) :
    finTwoCoordMult e Δ = Δ e := rfl

/-- Boundary divisor $\frac{1}{2}[0] + \frac{1}{2}[1]$ on `Fin 2`. -/
@[expose]
noncomputable def finTwoHalfDivisor : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 (1 / 2 : ℝ) + Finsupp.single 1 (1 / 2 : ℝ)

/-- Definitional unfolding of `finTwoHalfDivisor`. -/
lemma finTwoHalfDivisor_def :
    finTwoHalfDivisor = Finsupp.single 0 (1 / 2 : ℝ) + Finsupp.single 1 (1 / 2 : ℝ) := rfl

/-- Reduced boundary divisor $1 \cdot [0]$ on `Fin 2`. -/
@[expose]
noncomputable def finTwoBoundaryOneZero : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 (1 : ℝ)

/-- Definitional unfolding of `finTwoBoundaryOneZero`. -/
lemma finTwoBoundaryOneZero_def : finTwoBoundaryOneZero = Finsupp.single 0 (1 : ℝ) := rfl

/-- Non-subboundary divisor $2 \cdot [0]$ on `Fin 2` with nontrivial excess part. -/
@[expose]
noncomputable def finTwoExcessDivisor : RealWeilDivisor (Fin 2) :=
  Finsupp.single 0 (2 : ℝ)

/-- Definitional unfolding of `finTwoExcessDivisor`. -/
lemma finTwoExcessDivisor_def : finTwoExcessDivisor = Finsupp.single 0 (2 : ℝ) := rfl

/-- Positive klt witness on `RealWeilDivisor (Fin 2)`. -/
theorem isKltOn_finTwoHalfDivisor :
    IsKltOn Set.univ (fun e : Fin 2 ↦ {e}) (fun _ ↦ 0) finTwoCoordMult
      finTwoHalfDivisor Set.univ := by
  intro e _ _; rw [logDiscrepancy_def, finTwoCoordMult_apply]
  fin_cases e <;> (simp [finTwoHalfDivisor]; norm_num)

/-- Negative klt witness on `RealWeilDivisor (Fin 2)`: the reduced boundary $1 \cdot [0]$ has log
discrepancy $0$ at $e = 0$ and is therefore not klt. -/
theorem not_isKltOn_finTwoBoundaryOneZero :
    ¬ IsKltOn Set.univ (fun e : Fin 2 ↦ {e}) (fun _ ↦ 0) finTwoCoordMult
      finTwoBoundaryOneZero Set.univ := by
  intro h
  have h0 := h 0 trivial ⟨0, Set.mem_singleton 0, trivial⟩
  rw [logDiscrepancy_def, finTwoCoordMult_apply] at h0
  simp [finTwoBoundaryOneZero] at h0

/-- Positive dlt witness on `RealWeilDivisor (Fin 2)` when `{0}` lies in the snc locus. -/
theorem isDltOn_finTwoBoundaryOneZero :
    IsDltOn Set.univ (fun e : Fin 2 ↦ {e}) ({0} : Set (Fin 2)) (fun _ ↦ 0) finTwoCoordMult
      finTwoBoundaryOneZero Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RealWeilDivisor.isBoundary_iff]
    intro x; fin_cases x <;> simp [finTwoBoundaryOneZero]
  · intro e _ _
    rw [logDiscrepancy_def, finTwoCoordMult_apply]
    fin_cases e <;> simp [finTwoBoundaryOneZero]
  · intro e _ _ hsub
    rw [logDiscrepancy_def, finTwoCoordMult_apply]
    fin_cases e
    · exact False.elim (hsub Set.Subset.rfl)
    · simp [finTwoBoundaryOneZero]

/-- Negative dlt witness on `RealWeilDivisor (Fin 2)` when the snc locus is empty. -/
theorem not_isDltOn_finTwoBoundaryOneZero_empty :
    ¬ IsDltOn Set.univ (fun e : Fin 2 ↦ {e}) (∅ : Set (Fin 2)) (fun _ ↦ 0) finTwoCoordMult
      finTwoBoundaryOneZero Set.univ := by
  rintro ⟨-, -, hpos⟩
  have h0 := hpos 0 trivial ⟨0, Set.mem_singleton 0, trivial⟩ (by simp)
  rw [logDiscrepancy_def, finTwoCoordMult_apply] at h0
  simp [finTwoBoundaryOneZero] at h0

/-- Positive log canonical witness on `RealWeilDivisor (Fin 2)`. -/
theorem isLogCanonicalOn_finTwoBoundaryOneZero :
    IsLogCanonicalOn Set.univ (fun e : Fin 2 ↦ {e}) (fun _ ↦ 0) finTwoCoordMult
      finTwoBoundaryOneZero Set.univ :=
  isDltOn_finTwoBoundaryOneZero.2.1

/-- Negative log canonical witness on `RealWeilDivisor (Fin 2)`: the divisor $2 \cdot [0]$ has log
discrepancy $-1 < 0$ at $e = 0$. -/
theorem not_isLogCanonicalOn_finTwoExcessDivisor :
    ¬ IsLogCanonicalOn Set.univ (fun e : Fin 2 ↦ {e}) (fun _ ↦ 0) finTwoCoordMult
      finTwoExcessDivisor Set.univ := by
  intro h
  have h0 := h 0 trivial ⟨0, Set.mem_singleton 0, trivial⟩
  rw [logDiscrepancy_def, finTwoCoordMult_apply] at h0
  simp [finTwoExcessDivisor] at h0

end Witnesses

end TauCeti.AlgebraicGeometry
