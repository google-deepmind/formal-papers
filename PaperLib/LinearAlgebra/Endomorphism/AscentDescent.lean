module

public import PaperLib.Algebra.Module.AscentDescent
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent

import Mathlib.RingTheory.Artinian.Module

/-!
# Operator Ascent, Descent, Taylor's Equality Theorem, and Drazin Splittings

Iterating a linear endomorphism $f \in \mathrm{End}_R(M)$ produces an ascending chain of kernels
$\ker(f^0) \le \ker(f^1) \le \ker(f^2) \le \cdots$ and a descending chain of images
$\mathrm{im}(f^0) \ge \mathrm{im}(f^1) \ge \mathrm{im}(f^2) \ge \cdots$. While either chain can
stabilize alone on an infinite-dimensional module (as witnessed by unilateral shifts on
$\mathbb{N} \to_0 R$), simultaneous stabilization forces their minimal stabilization indices in
$\mathbb{N}_\infty$ to coincide and characterizes algebraic Drazin invertibility in the
endomorphism ring $\mathrm{End}_R(M)$.

Building on `PaperLib.Algebra.Module.AscentDescent`, `TauCeti.LinearAlgebra.End.RangePow`, and
`PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent`, this module develops:

1. **Guarded finite-index stabilization, rigidity, and dimension bounds**: finite-index projections
   `f.ascent.toNat` and `f.descent.toNat` guarded by `f.HasFiniteAscent` and `f.HasFiniteDescent`,
   strict progression below `f.ascent` and `f.descent`, zero-index characterizations of
   injectivity and surjectivity, injective/surjective rigidity, and `finrank` bounds over division
   rings.
2. **Taylor's finite-index splitting and restricted range automorphism**: building on
   `Module.End.ascent_eq_descent`, equality of finite stabilization indices
   `Module.End.toNat_ascent_eq_toNat_descent`, complementary Fitting decomposition
   `M = ker(f^d) ⊕ im(f^d)` at `d = f.ascent.toNat`
   (`Module.End.isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent`), nilpotent action of exponent
   `d` on `ker(f^d)` (`Module.End.pow_restrict_ker_pow_toNat_ascent_eq_zero`), and the restricted
   linear automorphism on `im(f^d)` (`Module.End.restrictRangePowAscentEquiv`).
3. **Operator characterization of Drazin and group invertibility**: explicit operator Drazin
   inverse `Module.End.fittingDrazinInverse`, equivalence of `IsDrazinInvertible f` with
   `f.HasFiniteAscent ∧ f.HasFiniteDescent` (and `f.ascent < ⊤ ∧ f.descent < ⊤`), identification of
   `drazinIndex f` with `f.ascent` and `f.descent` in both `ℕ∞` and `ℕ`, range and kernel formulas
   for `drazinInverse f`, equality of `drazinSpectralIdempotent f` with the canonical Fitting
   projection onto `ker(f^d)` along `im(f^d)`, and three-way operator characterizations of
   `IsGroupInvertible f`.
4. **Shift and index-`2` Drazin witnesses**: surjectivity, injectivity, asymmetric infinite
   stabilization, and Drazin non-invertibility of `Module.End.finsuppLeftShift` and
   `Module.End.finsuppRightShift` over nontrivial rings, together with
   `Module.End.intTripleIndexTwoEndo` on `ℤ × (ℤ × ℤ)` of exact ascent, descent, and Drazin index
   `2` (neither nilpotent nor group invertible).

## Main declarations

- `Module.End.HasFiniteAscent.natCast_toNat_ascent`,
  `Module.End.HasFiniteAscent.hasAscentAt_toNat_ascent`,
  `Module.End.HasFiniteAscent.toNat_ascent_le_iff`, `Module.End.lt_ker_pow_succ_of_lt_ascent`,
  `Module.End.HasFiniteDescent.natCast_toNat_descent`,
  `Module.End.HasFiniteDescent.hasDescentAt_toNat_descent`,
  `Module.End.HasFiniteDescent.toNat_descent_le_iff`, `Module.End.range_pow_succ_lt_of_lt_descent`,
  `Module.End.injective_iff_ascent_eq_zero`, `Module.End.surjective_iff_descent_eq_zero`,
  `Module.End.HasFiniteAscent.bijective_of_surjective`,
  `Module.End.HasFiniteDescent.bijective_of_injective`,
  `Module.End.ascent_le_finrank`, `Module.End.toNat_ascent_le_finrank`,
  `Module.End.descent_le_finrank`, `Module.End.toNat_descent_le_finrank`.
- `Module.End.toNat_ascent_eq_toNat_descent`,
  `Module.End.isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent`,
  `Module.End.pow_restrict_ker_pow_toNat_ascent_eq_zero`, `Module.End.restrictRangePowAscentEquiv`:
  finite-index Taylor equality and canonical Fitting core-nilpotent splitting.
- `Module.End.fittingDrazinInverse`, `Module.End.isDrazinInverseOf_fittingDrazinInverse`,
  `Module.End.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent`,
  `Module.End.isDrazinInvertible_iff_ascent_lt_top_and_descent_lt_top`,
  `Module.End.drazinInverse_eq_fittingDrazinInverse`, `Module.End.natCast_drazinIndex_eq_ascent`,
  `Module.End.drazinIndex_eq_toNat_ascent`, `Module.End.natCast_drazinIndex_eq_descent`,
  `Module.End.drazinIndex_eq_toNat_descent`,
  `Module.End.isCompl_ker_pow_drazinIndex_range_pow_drazinIndex`, `Module.End.range_drazinInverse`,
  `Module.End.ker_drazinInverse`, `Module.End.drazinSpectralIdempotent_eq_projection`,
  `Module.End.isGroupInvertible_iff_ascent_le_one_and_descent_le_one`,
  `Module.End.isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq`,
  `Module.End.isGroupInvertible_iff_isCompl_ker_range`.
- `Module.End.surjective_finsuppLeftShift`, `Module.End.injective_finsuppRightShift`,
  `Module.End.not_hasFiniteAscent_finsuppLeftShift`,
  `Module.End.not_hasFiniteDescent_finsuppRightShift`,
  `Module.End.not_isDrazinInvertible_finsuppLeftShift`,
  `Module.End.not_isDrazinInvertible_finsuppRightShift`, `Module.End.intTripleIndexTwoEndo`:
  asymmetric shift and index-`2` Drazin endomorphism witnesses.
-/

@[expose] public section

namespace Module.End

/-! ### 1. Guarded finite-index stabilization and zero-index surjectivity -/

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- When an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ has finite ascent, casting
its finite ascent index `f.ascent.toNat` back to $\mathbb{N}_\infty$ recovers `f.ascent`. -/
theorem HasFiniteAscent.natCast_toNat_ascent {f : Module.End R M} (hf : f.HasFiniteAscent) :
    (f.ascent.toNat : ℕ∞) = f.ascent :=
  ENat.natCast_toNat ((ascent_lt_top_iff f).mpr hf).ne

/-- When an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ has finite ascent, $f$ has
ascent at its finite ascent index `f.ascent.toNat`. -/
theorem HasFiniteAscent.hasAscentAt_toNat_ascent {f : Module.End R M} (hf : f.HasFiniteAscent) :
    f.HasAscentAt f.ascent.toNat :=
  (ascent_le_natCast_iff f _).mp hf.natCast_toNat_ascent.ge

/-- When an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ has finite ascent, its
ascending kernel chain stabilizes at `f.ascent.toNat`. -/
theorem HasFiniteAscent.ker_pow_toNat_ascent_succ_eq {f : Module.End R M}
    (hf : f.HasFiniteAscent) :
    LinearMap.ker (f ^ (f.ascent.toNat + 1)) = LinearMap.ker (f ^ f.ascent.toNat) :=
  hf.hasAscentAt_toNat_ascent.symm

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ with finite ascent,
`f.ascent.toNat ≤ n` holds if and only if $\ker(f^{n+1}) = \ker(f^n)$. -/
theorem HasFiniteAscent.toNat_ascent_le_iff {f : Module.End R M} (hf : f.HasFiniteAscent)
    {n : ℕ} :
    f.ascent.toNat ≤ n ↔ LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ n) := by
  rw [← ENat.natCast_le_natCast, hf.natCast_toNat_ascent, ascent_le_natCast_iff,
    hasAscentAt_iff, eq_comm]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ with finite ascent and
`f.ascent.toNat ≤ n`, $\ker(f^n) = \ker(f^{\mathrm{toNat}(\mathrm{asc}(f))})$. -/
theorem HasFiniteAscent.ker_pow_eq_of_toNat_ascent_le {f : Module.End R M}
    (hf : f.HasFiniteAscent) {n : ℕ} (hle : f.ascent.toNat ≤ n) :
    LinearMap.ker (f ^ n) = LinearMap.ker (f ^ f.ascent.toNat) :=
  hf.hasAscentAt_toNat_ascent.ker_pow_eq_of_le hle

/-- Strict kernel progression below $\mathrm{asc}(f)$: for any endomorphism
$f \in \mathrm{End}_R(M)$ over a semiring $R$ and any $k \in \mathbb{N}$ with
$(k : \mathbb{N}_\infty) < \mathrm{asc}(f)$, $\ker(f^k) < \ker(f^{k+1})$. -/
theorem lt_ker_pow_succ_of_lt_ascent {f : Module.End R M} {k : ℕ} (hk : (k : ℕ∞) < f.ascent) :
    LinearMap.ker (f ^ k) < LinearMap.ker (f ^ (k + 1)) :=
  lt_of_le_of_ne (f.iterateKer.monotone (Nat.le_succ k)) fun heq ↦
    hk.not_ge ((ascent_le_natCast_iff f k).mpr heq)

/-- When an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ has finite descent, casting
its finite descent index `f.descent.toNat` back to $\mathbb{N}_\infty$ recovers `f.descent`. -/
theorem HasFiniteDescent.natCast_toNat_descent {f : Module.End R M} (hf : f.HasFiniteDescent) :
    (f.descent.toNat : ℕ∞) = f.descent :=
  ENat.natCast_toNat ((descent_lt_top_iff f).mpr hf).ne

/-- When an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ has finite descent, $f$ has
descent at its finite descent index `f.descent.toNat`. -/
theorem HasFiniteDescent.hasDescentAt_toNat_descent {f : Module.End R M}
    (hf : f.HasFiniteDescent) :
    f.HasDescentAt f.descent.toNat :=
  (descent_le_natCast_iff f _).mp hf.natCast_toNat_descent.ge

/-- When an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ has finite descent, its
descending range chain stabilizes at `f.descent.toNat`. -/
theorem HasFiniteDescent.range_pow_toNat_descent_succ_eq {f : Module.End R M}
    (hf : f.HasFiniteDescent) :
    LinearMap.range (f ^ (f.descent.toNat + 1)) = LinearMap.range (f ^ f.descent.toNat) :=
  hf.hasDescentAt_toNat_descent.symm

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ with finite descent,
`f.descent.toNat ≤ n` holds if and only if $\mathrm{im}(f^{n+1}) = \mathrm{im}(f^n)$. -/
theorem HasFiniteDescent.toNat_descent_le_iff {f : Module.End R M} (hf : f.HasFiniteDescent)
    {n : ℕ} :
    f.descent.toNat ≤ n ↔ LinearMap.range (f ^ (n + 1)) = LinearMap.range (f ^ n) := by
  rw [← ENat.natCast_le_natCast, hf.natCast_toNat_descent, descent_le_natCast_iff,
    hasDescentAt_iff, eq_comm]

/-- For an endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ with finite descent and
`f.descent.toNat ≤ n`, $\mathrm{im}(f^n) = \mathrm{im}(f^{\mathrm{toNat}(\mathrm{dsc}(f))})$. -/
theorem HasFiniteDescent.range_pow_eq_of_toNat_descent_le {f : Module.End R M}
    (hf : f.HasFiniteDescent) {n : ℕ} (hle : f.descent.toNat ≤ n) :
    LinearMap.range (f ^ n) = LinearMap.range (f ^ f.descent.toNat) :=
  hf.hasDescentAt_toNat_descent.range_pow_eq_of_le hle

/-- Strict image progression below $\mathrm{dsc}(f)$: for any endomorphism
$f \in \mathrm{End}_R(M)$ over a semiring $R$ and any $k \in \mathbb{N}$ with
$(k : \mathbb{N}_\infty) < \mathrm{dsc}(f)$, $\mathrm{im}(f^{k+1}) < \mathrm{im}(f^k)$. -/
theorem range_pow_succ_lt_of_lt_descent {f : Module.End R M} {k : ℕ} (hk : (k : ℕ∞) < f.descent) :
    LinearMap.range (f ^ (k + 1)) < LinearMap.range (f ^ k) :=
  lt_of_le_of_ne (f.iterateRange.monotone (Nat.le_succ k)) fun heq ↦
    hk.not_ge ((descent_le_natCast_iff f k).mpr heq.symm)

/-- An endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ is surjective if and only if
$\mathrm{dsc}(f) = 0$. -/
theorem surjective_iff_descent_eq_zero {f : Module.End R M} :
    Function.Surjective f ↔ f.descent = 0 := by
  rw [descent_eq_zero_iff, LinearMap.range_eq_top]

/-- Every surjective endomorphism $f \in \mathrm{End}_R(M)$ over a semiring $R$ has finite
descent. -/
theorem HasFiniteDescent.of_surjective {f : Module.End R M} (hsurj : Function.Surjective f) :
    f.HasFiniteDescent :=
  ⟨0, (descent_le_natCast_iff f 0).mp (surjective_iff_descent_eq_zero.mp hsurj).le⟩

end Semiring

/-! ### 2. Zero-index injectivity, injective–surjective rigidity, and `finrank` bounds -/

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$ is injective if and only if
$\mathrm{asc}(f) = 0$. -/
theorem injective_iff_ascent_eq_zero {f : Module.End R M} :
    Function.Injective f ↔ f.ascent = 0 := by
  rw [ascent_eq_zero_iff, LinearMap.ker_eq_bot]

/-- Every injective endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$ has finite ascent. -/
theorem HasFiniteAscent.of_injective {f : Module.End R M} (hinj : Function.Injective f) :
    f.HasFiniteAscent :=
  ⟨0, (ascent_le_natCast_iff f 0).mp (injective_iff_ascent_eq_zero.mp hinj).le⟩

/-- Surjective rigidity under finite ascent: any surjective endomorphism
$f \in \mathrm{End}_R(M)$ over a ring $R$ with finite ascent is bijective. -/
theorem HasFiniteAscent.bijective_of_surjective {f : Module.End R M} (hf : f.HasFiniteAscent)
    (hsurj : Function.Surjective f) :
    Function.Bijective f := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hsurj⟩
  obtain ⟨p, hp⟩ := hf
  have hrange : LinearMap.range (f ^ p) = ⊤ := by
    rw [LinearMap.range_eq_top, FunLike.coe_pow_eq_iterate]
    exact hsurj.iterate p
  simpa [hrange] using (hp.disjoint_ker_pow_range_pow 1).eq_bot

/-- Injective rigidity under finite descent: any injective endomorphism
$f \in \mathrm{End}_R(M)$ over a ring $R$ with finite descent is bijective. -/
theorem HasFiniteDescent.bijective_of_injective {f : Module.End R M} (hf : f.HasFiniteDescent)
    (hinj : Function.Injective f) :
    Function.Bijective f := by
  refine ⟨hinj, LinearMap.range_eq_top.mp ?_⟩
  obtain ⟨q, hq⟩ := hf
  have hker : LinearMap.ker (f ^ q) = ⊥ := by
    rw [LinearMap.ker_eq_bot, FunLike.coe_pow_eq_iterate]
    exact hinj.iterate q
  simpa [hker] using (hq.codisjoint_ker_pow_range_pow 1).eq_top

end Ring

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a finite-dimensional left vector space $V$ over a division ring $K$, every endomorphism
$f \in \mathrm{End}_K(V)$ satisfies `f.ascent.toNat ≤ Module.finrank K V`. -/
theorem toNat_ascent_le_finrank (f : Module.End K V) : f.ascent.toNat ≤ Module.finrank K V := by
  by_contra hlt
  push Not at hlt
  have ha : f.HasFiniteAscent := hasFiniteAscent_of_isNoetherian f
  have hlt' : (Module.finrank K V : ℕ∞) < f.ascent := by
    rw [← ha.natCast_toNat_ascent]
    exact ENat.natCast_lt_natCast.mpr hlt
  have hchain : ∀ j ≤ Module.finrank K V + 1, j ≤ Module.finrank K (LinearMap.ker (f ^ j)) := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hjlt : (j : ℕ∞) < f.ascent :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_succ_le_succ hj)) hlt'
      have hstrict := Submodule.finrank_lt_finrank_of_lt (lt_ker_pow_succ_of_lt_ascent hjlt)
      have ihj := ih (Nat.le_of_succ_le hj)
      omega
  have h1 := hchain (Module.finrank K V + 1) le_rfl
  have h2 := Submodule.finrank_le (LinearMap.ker (f ^ (Module.finrank K V + 1)))
  omega

/-- On a finite-dimensional left vector space $V$ over a division ring $K$, every endomorphism
$f \in \mathrm{End}_K(V)$ satisfies $\mathrm{asc}(f) \le \dim_K V$ in $\mathbb{N}_\infty$. -/
theorem ascent_le_finrank (f : Module.End K V) : f.ascent ≤ (Module.finrank K V : ℕ∞) := by
  rw [← (hasFiniteAscent_of_isNoetherian f).natCast_toNat_ascent]
  exact Nat.cast_le.mpr (toNat_ascent_le_finrank f)

/-- On a finite-dimensional left vector space $V$ over a division ring $K$, every endomorphism
$f \in \mathrm{End}_K(V)$ satisfies `f.descent.toNat ≤ Module.finrank K V`. -/
theorem toNat_descent_le_finrank (f : Module.End K V) : f.descent.toNat ≤ Module.finrank K V := by
  by_contra hlt
  push Not at hlt
  have hd : f.HasFiniteDescent := hasFiniteDescent_of_isArtinian f
  have hlt' : (Module.finrank K V : ℕ∞) < f.descent := by
    rw [← hd.natCast_toNat_descent]
    exact ENat.natCast_lt_natCast.mpr hlt
  have hchain : ∀ j ≤ Module.finrank K V + 1,
      Module.finrank K (LinearMap.range (f ^ j)) + j ≤ Module.finrank K V := by
    intro j hj
    induction j with
    | zero =>
      rw [pow_zero, one_eq_id, LinearMap.range_id, finrank_top, add_zero]
    | succ j ih =>
      have hjlt : (j : ℕ∞) < f.descent :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_succ_le_succ hj)) hlt'
      have hstrict := Submodule.finrank_lt_finrank_of_lt (range_pow_succ_lt_of_lt_descent hjlt)
      have ihj := ih (Nat.le_of_succ_le hj)
      omega
  have h1 := hchain (Module.finrank K V + 1) le_rfl
  omega

/-- On a finite-dimensional left vector space $V$ over a division ring $K$, every endomorphism
$f \in \mathrm{End}_K(V)$ satisfies $\mathrm{dsc}(f) \le \dim_K V$ in $\mathbb{N}_\infty$. -/
theorem descent_le_finrank (f : Module.End K V) : f.descent ≤ (Module.finrank K V : ℕ∞) := by
  rw [← (hasFiniteDescent_of_isArtinian f).natCast_toNat_descent]
  exact Nat.cast_le.mpr (toNat_descent_le_finrank f)

end DivisionRing

/-! ### 3. Taylor's finite-index equality and Fitting core–nilpotent splitting -/

section TaylorSplitting

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If $f \in \mathrm{End}_R(M)$ over a ring $R$ has both finite ascent and finite descent, then
its finite ascent and descent indices coincide (`f.ascent.toNat = f.descent.toNat`). -/
theorem toNat_ascent_eq_toNat_descent {f : Module.End R M} (ha : f.HasFiniteAscent)
    (hd : f.HasFiniteDescent) :
    f.ascent.toNat = f.descent.toNat :=
  congrArg ENat.toNat (ascent_eq_descent ha hd)

/-- Under finite ascent and finite descent over a ring $R$, the module $M$ splits as
$\ker(f^d) \oplus \mathrm{im}(f^d)$ at $d = \mathrm{toNat}(\mathrm{asc}(f))$. -/
theorem isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent) :
    IsCompl (LinearMap.ker (f ^ f.ascent.toNat)) (LinearMap.range (f ^ f.ascent.toNat)) :=
  isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha.hasAscentAt_toNat_ascent
    (toNat_ascent_eq_toNat_descent ha hd ▸ hd.hasDescentAt_toNat_descent)

/-- At $d = \mathrm{toNat}(\mathrm{asc}(f))$ over a ring $R$, restricting $f$ to $\ker(f^d)$
yields an endomorphism whose $d$-th power is $0$. -/
theorem pow_restrict_ker_pow_toNat_ascent_eq_zero {f : Module.End R M} :
    (f.restrict (f.mapsTo_ker_pow f.ascent.toNat) :
      Module.End R (LinearMap.ker (f ^ f.ascent.toNat))) ^ f.ascent.toNat = 0 :=
  f.pow_restrict_ker_pow_eq_zero f.ascent.toNat

/-- Under finite ascent and finite descent over a ring $R$, $f \in \mathrm{End}_R(M)$ restricts to
an $R$-linear automorphism of the stable image $\mathrm{im}(f^d)$ at
$d = \mathrm{toNat}(\mathrm{asc}(f))$. -/
noncomputable def restrictRangePowAscentEquiv {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent) :
    LinearMap.range (f ^ f.ascent.toNat) ≃ₗ[R] LinearMap.range (f ^ f.ascent.toNat) :=
  LinearEquiv.ofBijective (f.restrict (f.mapsTo_range_pow f.ascent.toNat)) <|
    f.bijective_restrict_range_pow_of_stable f.ascent.toNat ha.ker_pow_toNat_ascent_succ_eq <| by
      rw [toNat_ascent_eq_toNat_descent ha hd]
      exact hd.range_pow_toNat_descent_succ_eq

/-- Definitional unfolding of `Module.End.restrictRangePowAscentEquiv`. -/
theorem restrictRangePowAscentEquiv_def {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent) :
    restrictRangePowAscentEquiv ha hd =
      LinearEquiv.ofBijective (f.restrict (f.mapsTo_range_pow f.ascent.toNat))
        (f.bijective_restrict_range_pow_of_stable f.ascent.toNat ha.ker_pow_toNat_ascent_succ_eq
          (by rw [toNat_ascent_eq_toNat_descent ha hd]
              exact hd.range_pow_toNat_descent_succ_eq)) :=
  rfl

/-- Coercion of `restrictRangePowAscentEquiv ha hd x` back to $M$ equals $f(x)$. -/
@[simp, grind =]
theorem coe_restrictRangePowAscentEquiv_apply {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent)
    (x : LinearMap.range (f ^ f.ascent.toNat)) :
    (restrictRangePowAscentEquiv ha hd x : M) = f x := rfl

end TaylorSplitting

/-! ### 4. Operator characterization of Drazin and group invertibility in `Module.End R M` -/

section DrazinCharacterization

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Any index-$k$ Drazin inverse of $f \in \mathrm{End}_R(M)$ over a ring $R$ implies that $f$
has ascent at $k$. -/
theorem hasAscentAt_of_isDrazinInverseOf {f g : Module.End R M} {k : ℕ}
    (h : IsDrazinInverseOf f g k) : f.HasAscentAt k := by
  refine le_antisymm (f.iterateKer.monotone (Nat.le_succ k)) fun x hx ↦ LinearMap.mem_ker.mpr ?_
  have hmul : g * f ^ (k + 1) = f ^ k := h.mul_pow_succ_eq_pow le_rfl
  rw [← hmul, _root_.mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]

/-- Any index-$k$ Drazin inverse of $f \in \mathrm{End}_R(M)$ over a ring $R$ implies that $f$
has descent at $k$. -/
theorem hasDescentAt_of_isDrazinInverseOf {f g : Module.End R M} {k : ℕ}
    (h : IsDrazinInverseOf f g k) : f.HasDescentAt k := by
  refine le_antisymm ?_ (f.iterateRange.monotone (Nat.le_succ k))
  rintro _ ⟨x, rfl⟩
  exact ⟨g x, by rw [← _root_.mul_apply_eq_comp, h.pow_succ_mul_eq_pow le_rfl]⟩

/-- Any index-$k$ Drazin inverse of $f \in \mathrm{End}_R(M)$ over a ring $R$ forces
$\ker(f^{k+1}) = \ker(f^k)$. -/
theorem ker_pow_succ_eq_of_isDrazinInverseOf {f g : Module.End R M} {k : ℕ}
    (h : IsDrazinInverseOf f g k) :
    LinearMap.ker (f ^ (k + 1)) = LinearMap.ker (f ^ k) :=
  (hasAscentAt_of_isDrazinInverseOf h).symm

/-- Any index-$k$ Drazin inverse of $f \in \mathrm{End}_R(M)$ over a ring $R$ forces
$\mathrm{im}(f^{k+1}) = \mathrm{im}(f^k)$. -/
theorem range_pow_succ_eq_of_isDrazinInverseOf {f g : Module.End R M} {k : ℕ}
    (h : IsDrazinInverseOf f g k) :
    LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) :=
  (hasDescentAt_of_isDrazinInverseOf h).symm

/-- Explicit operator Drazin inverse of $f \in \mathrm{End}_R(M)$ over a ring $R$ constructed
from finite ascent and finite descent: $\alpha^{-1}$ on $\mathrm{im}(f^d)$ and $0$ on
$\ker(f^d)$ along $M = \ker(f^d) \oplus \mathrm{im}(f^d)$ at
$d = \mathrm{toNat}(\mathrm{asc}(f))$. -/
noncomputable def fittingDrazinInverse {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent) : Module.End R M :=
  (LinearMap.range (f ^ f.ascent.toNat)).subtype ∘ₗ
    (restrictRangePowAscentEquiv ha hd).symm.toLinearMap ∘ₗ
    Submodule.projectionOnto _ _ (isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent ha hd).symm

/-- Definitional unfolding of `Module.End.fittingDrazinInverse`. -/
theorem fittingDrazinInverse_def {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent) :
    fittingDrazinInverse ha hd =
      (LinearMap.range (f ^ f.ascent.toNat)).subtype ∘ₗ
        (restrictRangePowAscentEquiv ha hd).symm.toLinearMap ∘ₗ
        Submodule.projectionOnto _ _
          (isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent ha hd).symm := rfl

private lemma fittingDrazinInverse_apply_of_mem_ker {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent) {u : M}
    (hu : u ∈ LinearMap.ker (f ^ f.ascent.toNat)) :
    fittingDrazinInverse ha hd u = 0 := by
  rw [fittingDrazinInverse_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_of_mem_right
      (isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent ha hd).symm hu,
    map_zero, map_zero]

private lemma fittingDrazinInverse_apply_of_mem_range {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent)
    (v : LinearMap.range (f ^ f.ascent.toNat)) :
    fittingDrazinInverse ha hd v = ((restrictRangePowAscentEquiv ha hd).symm v : M) := by
  rw [fittingDrazinInverse_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.projectionOnto_apply_left
      (isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent ha hd).symm v,
    LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]

/-- For $f \in \mathrm{End}_R(M)$ over a ring $R$ with finite ascent and finite descent,
`fittingDrazinInverse ha hd` is a Drazin inverse of $f$ of index `f.ascent.toNat`. -/
theorem isDrazinInverseOf_fittingDrazinInverse {f : Module.End R M}
    (ha : f.HasFiniteAscent) (hd : f.HasFiniteDescent) :
    IsDrazinInverseOf f (fittingDrazinInverse ha hd) f.ascent.toNat := by
  set d := f.ascent.toNat
  set g := fittingDrazinInverse ha hd
  set α := restrictRangePowAscentEquiv ha hd
  have hcompl := isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent ha hd
  have hspan : LinearMap.ker (f ^ d) ⊔ LinearMap.range (f ^ d) = ⊤ := hcompl.sup_eq_top
  have heq_on : ∀ l r : Module.End R M,
      (∀ u ∈ LinearMap.ker (f ^ d), l u = r u) →
      (∀ v : LinearMap.range (f ^ d), l v = r v) → l = r := by
    intro l r hk hr
    ext x
    have hx : x ∈ LinearMap.ker (f ^ d) ⊔ LinearMap.range (f ^ d) := by rw [hspan]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, map_add, hk u hu, hr ⟨v, hv⟩]
  have hfg_ker : ∀ u ∈ LinearMap.ker (f ^ d), (f * g) u = 0 := fun u hu ↦ by
    rw [_root_.mul_apply_eq_comp, fittingDrazinInverse_apply_of_mem_ker ha hd hu, map_zero]
  have hgf_ker : ∀ u ∈ LinearMap.ker (f ^ d), (g * f) u = 0 := fun u hu ↦ by
    rw [_root_.mul_apply_eq_comp,
      fittingDrazinInverse_apply_of_mem_ker ha hd (f.mapsTo_ker_pow d hu)]
  have hfg_range : ∀ v : LinearMap.range (f ^ d), (f * g) v = v := fun v ↦ by
    rw [_root_.mul_apply_eq_comp, fittingDrazinInverse_apply_of_mem_range ha hd v]
    exact congrArg Subtype.val (α.apply_symm_apply v)
  have hgf_range : ∀ v : LinearMap.range (f ^ d), (g * f) v = v := fun v ↦ by
    have hfv : f v = (α v : M) := rfl
    rw [_root_.mul_apply_eq_comp, hfv, fittingDrazinInverse_apply_of_mem_range ha hd (α v)]
    exact congrArg Subtype.val (α.symm_apply_apply v)
  refine isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨?_, ?_, ?_⟩
  · exact heq_on (f * g) (g * f)
      (fun u hu ↦ (hfg_ker u hu).trans (hgf_ker u hu).symm)
      (fun v ↦ (hfg_range v).trans (hgf_range v).symm)
  · refine heq_on (g * f * g) g (fun u hu ↦ ?_) (fun v ↦ ?_)
    · rw [mul_assoc, _root_.mul_apply_eq_comp, hfg_ker u hu, map_zero,
        fittingDrazinInverse_apply_of_mem_ker ha hd hu]
    · rw [mul_assoc, _root_.mul_apply_eq_comp, hfg_range v]
  · refine heq_on (f ^ (d + 1) * g) (f ^ d) (fun u hu ↦ ?_) (fun v ↦ ?_)
    · rw [_root_.mul_apply_eq_comp, fittingDrazinInverse_apply_of_mem_ker ha hd hu, map_zero,
        LinearMap.mem_ker.mp hu]
    · rw [pow_succ, mul_assoc, _root_.mul_apply_eq_comp, hfg_range v]

/-- **Operator characterization of Drazin invertibility**: $f \in \mathrm{End}_R(M)$ over a ring
$R$ is Drazin invertible in $\mathrm{End}_R(M)$ if and only if $f$ has both finite ascent and
finite descent. -/
theorem isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent {f : Module.End R M} :
    IsDrazinInvertible f ↔ f.HasFiniteAscent ∧ f.HasFiniteDescent := by
  refine ⟨fun ⟨g, k, h⟩ ↦
    ⟨⟨k, hasAscentAt_of_isDrazinInverseOf h⟩, ⟨k, hasDescentAt_of_isDrazinInverseOf h⟩⟩,
    fun ⟨ha, hd⟩ ↦ ⟨fittingDrazinInverse ha hd, f.ascent.toNat,
      isDrazinInverseOf_fittingDrazinInverse ha hd⟩⟩

/-- Extended-natural formulation of Drazin invertibility: $f \in \mathrm{End}_R(M)$ over a ring $R$
is Drazin invertible if and only if $\mathrm{asc}(f) < \infty$ and $\mathrm{dsc}(f) < \infty$ in
$\mathbb{N}_\infty$. -/
theorem isDrazinInvertible_iff_ascent_lt_top_and_descent_lt_top {f : Module.End R M} :
    IsDrazinInvertible f ↔ f.ascent < ⊤ ∧ f.descent < ⊤ := by
  rw [isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent, ascent_lt_top_iff,
    descent_lt_top_iff]

/-- Every Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$ has finite
ascent. -/
theorem hasFiniteAscent_of_isDrazinInvertible {f : Module.End R M} (hf : IsDrazinInvertible f) :
    f.HasFiniteAscent :=
  (isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hf).1

/-- Every Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$ has finite
descent. -/
theorem hasFiniteDescent_of_isDrazinInvertible {f : Module.End R M} (hf : IsDrazinInvertible f) :
    f.HasFiniteDescent :=
  (isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hf).2

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$, its Drazin
inverse coincides with `fittingDrazinInverse`. -/
theorem drazinInverse_eq_fittingDrazinInverse {f : Module.End R M} (hf : IsDrazinInvertible f) :
    drazinInverse f =
      fittingDrazinInverse (hasFiniteAscent_of_isDrazinInvertible hf)
        (hasFiniteDescent_of_isDrazinInvertible hf) :=
  (isDrazinInverseOf_fittingDrazinInverse
    (hasFiniteAscent_of_isDrazinInvertible hf)
    (hasFiniteDescent_of_isDrazinInvertible hf)).eq_drazinInverse.symm

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$,
`drazinIndex f = f.ascent.toNat`. -/
theorem drazinIndex_eq_toNat_ascent {f : Module.End R M} (hf : IsDrazinInvertible f) :
    drazinIndex f = f.ascent.toNat := by
  have ha := hasFiniteAscent_of_isDrazinInvertible hf
  have hd := hasFiniteDescent_of_isDrazinInvertible hf
  exact le_antisymm (isDrazinInverseOf_fittingDrazinInverse ha hd).drazinIndex_le
    (ha.toNat_ascent_le_iff.mpr
      (ker_pow_succ_eq_of_isDrazinInverseOf hf.isDrazinInverseOf_drazinInverse))

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$,
`drazinIndex f` cast to $\mathbb{N}_\infty$ equals $\mathrm{asc}(f)$. -/
theorem natCast_drazinIndex_eq_ascent {f : Module.End R M} (hf : IsDrazinInvertible f) :
    (drazinIndex f : ℕ∞) = f.ascent := by
  rw [drazinIndex_eq_toNat_ascent hf,
    (hasFiniteAscent_of_isDrazinInvertible hf).natCast_toNat_ascent]

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$,
`drazinIndex f` cast to $\mathbb{N}_\infty$ equals $\mathrm{dsc}(f)$. -/
theorem natCast_drazinIndex_eq_descent {f : Module.End R M} (hf : IsDrazinInvertible f) :
    (drazinIndex f : ℕ∞) = f.descent :=
  (natCast_drazinIndex_eq_ascent hf).trans
    (ascent_eq_descent (hasFiniteAscent_of_isDrazinInvertible hf)
      (hasFiniteDescent_of_isDrazinInvertible hf))

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$,
`drazinIndex f = f.descent.toNat`. -/
theorem drazinIndex_eq_toNat_descent {f : Module.End R M} (hf : IsDrazinInvertible f) :
    drazinIndex f = f.descent.toNat :=
  (drazinIndex_eq_toNat_ascent hf).trans
    (toNat_ascent_eq_toNat_descent (hasFiniteAscent_of_isDrazinInvertible hf)
      (hasFiniteDescent_of_isDrazinInvertible hf))

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$,
$M = \ker(f^d) \oplus \mathrm{im}(f^d)$ at $d = \mathrm{ind}(f)$. -/
theorem isCompl_ker_pow_drazinIndex_range_pow_drazinIndex {f : Module.End R M}
    (hf : IsDrazinInvertible f) :
    IsCompl (LinearMap.ker (f ^ drazinIndex f)) (LinearMap.range (f ^ drazinIndex f)) := by
  rw [drazinIndex_eq_toNat_ascent hf]
  exact isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent
    (hasFiniteAscent_of_isDrazinInvertible hf) (hasFiniteDescent_of_isDrazinInvertible hf)

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$,
$\mathrm{im}(f^D) = \mathrm{im}(f^{\mathrm{ind}(f)})$. -/
theorem range_drazinInverse {f : Module.End R M} (hf : IsDrazinInvertible f) :
    LinearMap.range (drazinInverse f) = LinearMap.range (f ^ drazinIndex f) := by
  have ha := hasFiniteAscent_of_isDrazinInvertible hf
  have hd := hasFiniteDescent_of_isDrazinInvertible hf
  rw [drazinInverse_eq_fittingDrazinInverse hf, drazinIndex_eq_toNat_ascent hf]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [fittingDrazinInverse_def, LinearMap.comp_apply, LinearMap.comp_apply]
    exact ((restrictRangePowAscentEquiv ha hd).symm _).property
  · intro hy
    refine ⟨(restrictRangePowAscentEquiv ha hd ⟨y, hy⟩ : M), ?_⟩
    exact (fittingDrazinInverse_apply_of_mem_range ha hd
      (restrictRangePowAscentEquiv ha hd ⟨y, hy⟩)).trans
      (congrArg Subtype.val ((restrictRangePowAscentEquiv ha hd).symm_apply_apply ⟨y, hy⟩))

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$,
$\ker(f^D) = \ker(f^{\mathrm{ind}(f)})$. -/
theorem ker_drazinInverse {f : Module.End R M} (hf : IsDrazinInvertible f) :
    LinearMap.ker (drazinInverse f) = LinearMap.ker (f ^ drazinIndex f) := by
  rw [drazinInverse_eq_fittingDrazinInverse hf, drazinIndex_eq_toNat_ascent hf,
    fittingDrazinInverse_def]
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    Submodule.coe_eq_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff,
    Submodule.projectionOnto_apply_eq_zero_iff]

/-- For a Drazin-invertible endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$, the Drazin
spectral idempotent $p_D(f) = 1 - f f^D$ coincides with the canonical direct-sum projection
`Submodule.projection` of $M = \ker(f^d) \oplus \mathrm{im}(f^d)$ onto $\ker(f^d)$ along
$\mathrm{im}(f^d)$ at $d = \mathrm{ind}(f)$. -/
theorem drazinSpectralIdempotent_eq_projection {f : Module.End R M}
    (hf : IsDrazinInvertible f) :
    drazinSpectralIdempotent f =
      (LinearMap.ker (f ^ drazinIndex f)).projection (LinearMap.range (f ^ drazinIndex f))
        (isCompl_ker_pow_drazinIndex_range_pow_drazinIndex hf) := by
  have ha := hasFiniteAscent_of_isDrazinInvertible hf
  have hd := hasFiniteDescent_of_isDrazinInvertible hf
  set hcompl := isCompl_ker_pow_drazinIndex_range_pow_drazinIndex hf
  ext x
  have hx : x ∈ LinearMap.ker (f ^ drazinIndex f) ⊔ LinearMap.range (f ^ drazinIndex f) := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, map_add]
  have hu' : u ∈ LinearMap.ker (f ^ f.ascent.toNat) := by rwa [← drazinIndex_eq_toNat_ascent hf]
  have hv' : v ∈ LinearMap.range (f ^ f.ascent.toNat) := by rwa [← drazinIndex_eq_toNat_ascent hf]
  have hpu : drazinSpectralIdempotent f u = u := by
    rw [drazinSpectralIdempotent_def, LinearMap.sub_apply, _root_.one_apply_eq_self,
      _root_.mul_apply_eq_comp, drazinInverse_eq_fittingDrazinInverse hf,
      fittingDrazinInverse_apply_of_mem_ker ha hd hu', map_zero, sub_zero]
  have hpv : drazinSpectralIdempotent f v = 0 := by
    rw [drazinSpectralIdempotent_def, LinearMap.sub_apply, _root_.one_apply_eq_self,
      _root_.mul_apply_eq_comp, drazinInverse_eq_fittingDrazinInverse hf,
      fittingDrazinInverse_apply_of_mem_range ha hd ⟨v, hv'⟩]
    have hfv : f ((restrictRangePowAscentEquiv ha hd).symm ⟨v, hv'⟩ : M) = v :=
      congrArg Subtype.val ((restrictRangePowAscentEquiv ha hd).apply_symm_apply ⟨v, hv'⟩)
    rw [hfv, sub_self]
  have hproj_u :
      (LinearMap.ker (f ^ drazinIndex f)).projection (LinearMap.range (f ^ drazinIndex f))
        hcompl u = u := by
    rw [Submodule.projection_apply, Submodule.projectionOnto_apply_of_mem_left hcompl hu]
  have hproj_v :
      (LinearMap.ker (f ^ drazinIndex f)).projection (LinearMap.range (f ^ drazinIndex f))
        hcompl v = 0 := by
    rw [Submodule.projection_apply, Submodule.projectionOnto_apply_of_mem_right hcompl hv,
      Submodule.coe_zero]
  rw [hpu, hpv, hproj_u, hproj_v, add_zero]

/-- An endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$ is group invertible if and only if
$\mathrm{asc}(f) \le 1$ and $\mathrm{dsc}(f) \le 1$ in $\mathbb{N}_\infty$. -/
theorem isGroupInvertible_iff_ascent_le_one_and_descent_le_one {f : Module.End R M} :
    IsGroupInvertible f ↔ f.ascent ≤ 1 ∧ f.descent ≤ 1 := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(ascent_le_natCast_iff f 1).mpr (hasAscentAt_of_isDrazinInverseOf hg),
      (descent_le_natCast_iff f 1).mpr (hasDescentAt_of_isDrazinInverseOf hg)⟩
  · rintro ⟨ha1, hd1⟩
    have ha : f.HasFiniteAscent := ⟨1, (ascent_le_natCast_iff f 1).mp ha1⟩
    have hd : f.HasFiniteDescent := ⟨1, (descent_le_natCast_iff f 1).mp hd1⟩
    have hle : f.ascent.toNat ≤ 1 := ENat.toNat_le_of_le_natCast ha1
    exact ⟨fittingDrazinInverse ha hd, (isDrazinInverseOf_fittingDrazinInverse ha hd).mono hle⟩

/-- An endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$ is group invertible if and only if
$\ker(f^2) = \ker(f)$ and $\mathrm{im}(f^2) = \mathrm{im}(f)$. -/
theorem isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq {f : Module.End R M} :
    IsGroupInvertible f ↔
      LinearMap.ker (f ^ 2) = LinearMap.ker f ∧ LinearMap.range (f ^ 2) = LinearMap.range f := by
  rw [isGroupInvertible_iff_ascent_le_one_and_descent_le_one]
  have ha : f.ascent ≤ 1 ↔ LinearMap.ker (f ^ 2) = LinearMap.ker f := by
    simpa only [Nat.cast_one, hasAscentAt_iff, pow_one, eq_comm] using ascent_le_natCast_iff f 1
  have hd : f.descent ≤ 1 ↔ LinearMap.range (f ^ 2) = LinearMap.range f := by
    simpa only [Nat.cast_one, hasDescentAt_iff, pow_one, eq_comm] using descent_le_natCast_iff f 1
  exact and_congr ha hd

/-- An endomorphism $f \in \mathrm{End}_R(M)$ over a ring $R$ is group invertible if and only if
$M = \ker(f) \oplus \mathrm{im}(f)$. -/
theorem isGroupInvertible_iff_isCompl_ker_range {f : Module.End R M} :
    IsGroupInvertible f ↔ IsCompl (LinearMap.ker f) (LinearMap.range f) := by
  rw [isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq]
  constructor
  · rintro ⟨hk, hr⟩
    have ha1 : f.HasAscentAt 1 := by simpa only [hasAscentAt_iff, pow_one] using hk.symm
    have hd1 : f.HasDescentAt 1 := by simpa only [hasDescentAt_iff, pow_one] using hr.symm
    simpa only [pow_one] using isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha1 hd1
  · intro hcompl
    refine ⟨le_antisymm (fun x hx ↦ ?_) ?_, le_antisymm ?_ ?_⟩
    · have hfx_ker : f x ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, ← _root_.mul_apply_eq_comp, ← sq]
        exact LinearMap.mem_ker.mp hx
      exact LinearMap.mem_ker.mpr
        (Submodule.disjoint_def.mp hcompl.disjoint _ hfx_ker (LinearMap.mem_range_self f x))
    · have h : LinearMap.ker (f ^ 1) ≤ LinearMap.ker (f ^ 2) :=
        f.iterateKer.monotone (Nat.le_succ 1)
      simpa only [pow_one] using h
    · have h : LinearMap.range (f ^ 2) ≤ LinearMap.range (f ^ 1) :=
        f.iterateRange.monotone (Nat.le_succ 1)
      simpa only [pow_one] using h
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ LinearMap.ker f ⊔ LinearMap.range f := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u, hu, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨w, by rw [map_add, LinearMap.mem_ker.mp hu, zero_add, sq, _root_.mul_apply_eq_comp]⟩

end DrazinCharacterization

/-! ### 5. Shift asymmetric stabilization and index-`2` Drazin witnesses -/

section Witnesses

section Semiring

variable {R : Type*} [Semiring R]

/-- Over any semiring $R$, the unilateral left shift `Module.End.finsuppLeftShift` on
$\mathbb{N} \to_0 R$ is surjective. -/
theorem surjective_finsuppLeftShift :
    Function.Surjective (finsuppLeftShift : Module.End R (ℕ →₀ R)) := fun b ↦
  ⟨finsuppRightShift b, LinearMap.congr_fun finsuppLeftShift_comp_finsuppRightShift b⟩

/-- Over any semiring $R$, the unilateral left shift `Module.End.finsuppLeftShift` on
$\mathbb{N} \to_0 R$ has finite descent. -/
theorem hasFiniteDescent_finsuppLeftShift :
    (finsuppLeftShift : Module.End R (ℕ →₀ R)).HasFiniteDescent :=
  .of_surjective surjective_finsuppLeftShift

/-- Over any semiring $R$, the unilateral right shift `Module.End.finsuppRightShift` on
$\mathbb{N} \to_0 R$ is injective. -/
theorem injective_finsuppRightShift :
    Function.Injective (finsuppRightShift : Module.End R (ℕ →₀ R)) := fun x y hxy ↦
  (LinearMap.congr_fun finsuppLeftShift_comp_finsuppRightShift x).symm.trans
    ((congrArg (finsuppLeftShift : Module.End R (ℕ →₀ R)) hxy).trans
      (LinearMap.congr_fun finsuppLeftShift_comp_finsuppRightShift y))

/-- Over any semiring $R$, the unilateral right shift `Module.End.finsuppRightShift` on
$\mathbb{N} \to_0 R$ has finite ascent. -/
theorem hasFiniteAscent_finsuppRightShift :
    (finsuppRightShift : Module.End R (ℕ →₀ R)).HasFiniteAscent :=
  ⟨0, (ascent_le_natCast_iff _ 0).mp ascent_finsuppRightShift.le⟩

/-- Over any nontrivial semiring $R$, the unilateral left shift `Module.End.finsuppLeftShift` on
$\mathbb{N} \to_0 R$ fails to have finite ascent. -/
theorem not_hasFiniteAscent_finsuppLeftShift [Nontrivial R] :
    ¬ (finsuppLeftShift : Module.End R (ℕ →₀ R)).HasFiniteAscent :=
  (ascent_eq_top_iff _).mp ascent_finsuppLeftShift

/-- Over any nontrivial semiring $R$, the unilateral right shift `Module.End.finsuppRightShift` on
$\mathbb{N} \to_0 R$ fails to have finite descent. -/
theorem not_hasFiniteDescent_finsuppRightShift [Nontrivial R] :
    ¬ (finsuppRightShift : Module.End R (ℕ →₀ R)).HasFiniteDescent :=
  (descent_eq_top_iff _).mp descent_finsuppRightShift

end Semiring

section Ring

variable {R : Type*} [Ring R] [Nontrivial R]

/-- Over any nontrivial ring $R$, the unilateral left shift `Module.End.finsuppLeftShift` on
$\mathbb{N} \to_0 R$ is not Drazin invertible in $\mathrm{End}_R(\mathbb{N} \to_0 R)$. -/
theorem not_isDrazinInvertible_finsuppLeftShift :
    ¬ IsDrazinInvertible (finsuppLeftShift : Module.End R (ℕ →₀ R)) := by
  rw [isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent]
  exact fun h ↦ not_hasFiniteAscent_finsuppLeftShift h.1

/-- Over any nontrivial ring $R$, the unilateral right shift `Module.End.finsuppRightShift` on
$\mathbb{N} \to_0 R$ is not Drazin invertible in $\mathrm{End}_R(\mathbb{N} \to_0 R)$. -/
theorem not_isDrazinInvertible_finsuppRightShift :
    ¬ IsDrazinInvertible (finsuppRightShift : Module.End R (ℕ →₀ R)) := by
  rw [isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent]
  exact fun h ↦ not_hasFiniteDescent_finsuppRightShift h.2

end Ring

/-- Integral endomorphism $T(x, (y, z)) = (x, (z, 0))$ on $\mathbb{Z} \times (\mathbb{Z} \times
\mathbb{Z})$ of exact ascent, descent, and Drazin index $2$. -/
def intTripleIndexTwoEndo : Module.End ℤ (ℤ × (ℤ × ℤ)) :=
  (LinearMap.fst ℤ ℤ (ℤ × ℤ)).prod
    (((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ))).prod 0)

/-- Definitional unfolding of `Module.End.intTripleIndexTwoEndo`. -/
theorem intTripleIndexTwoEndo_def :
    intTripleIndexTwoEndo =
      (LinearMap.fst ℤ ℤ (ℤ × ℤ)).prod
        (((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ))).prod 0) := rfl

/-- Pointwise evaluation of `intTripleIndexTwoEndo` sends $(x, (y, z))$ to $(x, (z, 0))$. -/
@[simp, grind =]
theorem intTripleIndexTwoEndo_apply (p : ℤ × (ℤ × ℤ)) :
    intTripleIndexTwoEndo p = (p.1, (p.2.2, 0)) := rfl

/-- Pointwise evaluation of `intTripleIndexTwoEndo ^ 2` sends $(x, (y, z))$ to $(x, (0, 0))$. -/
@[simp, grind =]
theorem intTripleIndexTwoEndo_sq_apply (p : ℤ × (ℤ × ℤ)) :
    (intTripleIndexTwoEndo ^ 2) p = (p.1, (0, 0)) := by
  simp [sq, _root_.mul_apply_eq_comp]

/-- Cube stabilization $T^3 = T^2$ for `Module.End.intTripleIndexTwoEndo`. -/
theorem intTripleIndexTwoEndo_cube_eq_sq :
    intTripleIndexTwoEndo ^ 3 = intTripleIndexTwoEndo ^ 2 := by
  apply LinearMap.ext
  rintro ⟨x, y, z⟩
  simp [pow_succ]

/-- `Module.End.intTripleIndexTwoEndo` has finite ascent. -/
theorem hasFiniteAscent_intTripleIndexTwoEndo : intTripleIndexTwoEndo.HasFiniteAscent :=
  ⟨2, by rw [hasAscentAt_iff, intTripleIndexTwoEndo_cube_eq_sq]⟩

/-- `Module.End.intTripleIndexTwoEndo` has finite descent. -/
theorem hasFiniteDescent_intTripleIndexTwoEndo : intTripleIndexTwoEndo.HasFiniteDescent :=
  ⟨2, by rw [hasDescentAt_iff, intTripleIndexTwoEndo_cube_eq_sq]⟩

/-- `Module.End.intTripleIndexTwoEndo` has exact ascent $2$ in $\mathbb{N}_\infty$. -/
@[simp, grind =] theorem ascent_intTripleIndexTwoEndo : intTripleIndexTwoEndo.ascent = 2 := by
  refine (ascent_eq_natCast_iff intTripleIndexTwoEndo 2).mpr
    ⟨by rw [hasAscentAt_iff, intTripleIndexTwoEndo_cube_eq_sq], fun m hm hma ↦ ?_⟩
  have h1 : intTripleIndexTwoEndo.HasAscentAt 1 := hma.mono (by omega)
  have hmem : ((0 : ℤ), ((0 : ℤ), (1 : ℤ))) ∈ LinearMap.ker (intTripleIndexTwoEndo ^ 2) := by
    rw [LinearMap.mem_ker, intTripleIndexTwoEndo_sq_apply]
    rfl
  rw [← h1, pow_one, LinearMap.mem_ker, intTripleIndexTwoEndo_apply] at hmem
  exact one_ne_zero (congrArg (fun p : ℤ × (ℤ × ℤ) ↦ p.2.1) hmem)

/-- `Module.End.intTripleIndexTwoEndo` has exact descent $2$ in $\mathbb{N}_\infty$. -/
@[simp, grind =] theorem descent_intTripleIndexTwoEndo : intTripleIndexTwoEndo.descent = 2 :=
  (ascent_eq_descent hasFiniteAscent_intTripleIndexTwoEndo
    hasFiniteDescent_intTripleIndexTwoEndo).symm.trans ascent_intTripleIndexTwoEndo

/-- `Module.End.intTripleIndexTwoEndo` is Drazin invertible in
$\mathrm{End}_{\mathbb{Z}}(\mathbb{Z} \times (\mathbb{Z} \times \mathbb{Z}))$. -/
theorem isDrazinInvertible_intTripleIndexTwoEndo : IsDrazinInvertible intTripleIndexTwoEndo :=
  isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
    ⟨hasFiniteAscent_intTripleIndexTwoEndo, hasFiniteDescent_intTripleIndexTwoEndo⟩

/-- `Module.End.intTripleIndexTwoEndo` has exact Drazin index $2$. -/
@[simp, grind =] theorem drazinIndex_intTripleIndexTwoEndo :
    drazinIndex intTripleIndexTwoEndo = 2 := by
  rw [drazinIndex_eq_toNat_ascent isDrazinInvertible_intTripleIndexTwoEndo,
    ascent_intTripleIndexTwoEndo]
  rfl

/-- `Module.End.intTripleIndexTwoEndo` is not group invertible. -/
theorem not_isGroupInvertible_intTripleIndexTwoEndo : ¬ IsGroupInvertible intTripleIndexTwoEndo :=
  fun ⟨_, hg⟩ ↦ by
    have hle := hg.drazinIndex_le
    rw [drazinIndex_intTripleIndexTwoEndo] at hle
    omega

/-- `Module.End.intTripleIndexTwoEndo` is not nilpotent. -/
theorem not_isNilpotent_intTripleIndexTwoEndo : ¬ IsNilpotent intTripleIndexTwoEndo := by
  rintro ⟨k, hk⟩
  have hfix : ∀ n : ℕ, (intTripleIndexTwoEndo ^ n) (1, (0, 0)) = (1, (0, 0)) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', _root_.mul_apply_eq_comp, ih, intTripleIndexTwoEndo_apply]
  have h0 := congrArg Prod.fst (DFunLike.congr_fun hk (1, (0, 0)))
  rw [hfix k] at h0
  exact one_ne_zero h0

end Witnesses

end Module.End
