module

public import Mathlib.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Field

/-!
# Discrete Signed Probability Distributions and Bayesian Inversion

Develops finitely supported discrete signed probability distributions
`ProbabilityTheory.SignedDist R X`: weight functions `X →₀ R` summing to `1` without a
nonnegativity constraint. Over a semiring `R`, `SignedDist R` forms a commutative affine monad
(`Unique` on `Unique` types) containing `Convexity.StdSimplex R X` via
`Convexity.StdSimplex.toSignedDist`, supporting parallel products (`SignedDist.prod`), Kleisli
composition (`SignedDist.kleisliComp`), and Cho–Jacobs Bayesian inversion
(`ProbabilityTheory.IsSignedDagger`, `ProbabilityTheory.signedDagger`), and separating from
`Convexity.StdSimplex` by failing strong affinity (`SignedDist.not_stronglyAffine`).

## Main declarations

* `ProbabilityTheory.SignedDist`, `ProbabilityTheory.SignedDist.single`,
  `ProbabilityTheory.SignedDist.map`, `ProbabilityTheory.SignedDist.bind`,
  `ProbabilityTheory.SignedDist.join`, `ProbabilityTheory.SignedDist.kleisliComp`,
  `ProbabilityTheory.SignedDist.prod`, `ProbabilityTheory.SignedDist.graphRight`,
  `ProbabilityTheory.SignedDist.graphLeft`, `ProbabilityTheory.SignedDist.uniform`.
* `ProbabilityTheory.SignedDist.instUnique`,
  `Convexity.StdSimplex.eq_map_pair_of_map_fst_eq_single`,
  `ProbabilityTheory.SignedDist.not_stronglyAffine`.
* `Convexity.StdSimplex.toSignedDist`, `ProbabilityTheory.IsSignedDagger`,
  `ProbabilityTheory.signedDagger`.

## References

* Bart Jacobs, Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*,
  arXiv:2312.12453 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Convexity
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Discrete signed distributions -/

/-- A finitely supported signed probability distribution on `X` with coefficients in `R` summing
to `1`. -/
structure SignedDist (R : Type*) [AddCommMonoid R] [One R] (X : Type*) where
  /-- The underlying finitely supported signed weight function. -/
  weights : X →₀ R
  /-- The signed weights sum to `1`. -/
  total : weights.sum (fun _ r ↦ r) = 1

namespace SignedDist

section AddCommMonoidOne

variable {R : Type*} [AddCommMonoid R] [One R] {X : Type*}

instance : FunLike (SignedDist R X) X R where
  coe σ := σ.weights
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact Finsupp.ext (congrFun h)

@[ext]
theorem ext {σ τ : SignedDist R X} (h : ∀ x, σ x = τ x) : σ = τ :=
  DFunLike.ext σ τ h

@[simp]
theorem weights_apply (σ : SignedDist R X) (x : X) : σ.weights x = σ x := rfl

@[simp]
theorem sum_weights (σ : SignedDist R X) : σ.weights.sum (fun _ r ↦ r) = 1 :=
  σ.total

@[simp]
theorem sum_fintype [Fintype X] (σ : SignedDist R X) : ∑ x, σ x = 1 := by
  simpa [Finsupp.sum_fintype] using σ.total

/-- Point-mass (Dirac) signed distribution concentrated at `x`. -/
def single (x : X) : SignedDist R X where
  weights := Finsupp.single x 1
  total := by simp

theorem single_def (x : X) : (single x : SignedDist R X) = ⟨Finsupp.single x 1, by simp⟩ := (rfl)

@[simp]
theorem weights_single (x : X) : (single x : SignedDist R X).weights = Finsupp.single x 1 := (rfl)

@[simp]
theorem single_apply [DecidableEq X] (x y : X) :
    (single x : SignedDist R X) y = if x = y then 1 else 0 := by
  rw [← weights_apply, weights_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Pushforward of a signed distribution along a function. -/
def map {Y : Type*} (g : X → Y) (σ : SignedDist R X) : SignedDist R Y where
  weights := σ.weights.mapDomain g
  total := by simp [Finsupp.sum_mapDomain_index]

theorem map_def {Y : Type*} (g : X → Y) (σ : SignedDist R X) :
    σ.map g = ⟨σ.weights.mapDomain g, by simp [Finsupp.sum_mapDomain_index]⟩ := (rfl)

@[simp]
theorem weights_map {Y : Type*} (g : X → Y) (σ : SignedDist R X) :
    (σ.map g).weights = σ.weights.mapDomain g := (rfl)

@[simp]
theorem map_id (σ : SignedDist R X) : σ.map id = σ := by
  ext x
  simp [← weights_apply]

theorem map_comp {Y Z : Type*} (σ : SignedDist R X) (g₁ : X → Y) (g₂ : Y → Z) :
    σ.map (g₂ ∘ g₁) = (σ.map g₁).map g₂ := by
  ext z
  simp [← weights_apply, ← Finsupp.mapDomain_comp]

@[simp]
theorem map_single {Y : Type*} (g : X → Y) (x : X) :
    (single (R := R) x).map g = single (g x) := by
  ext y
  simp [← weights_apply]

@[simp]
theorem map_const {Y : Type*} (σ : SignedDist R X) (y : Y) :
    σ.map (fun _ ↦ y) = single y := by
  classical
  ext z
  rw [← weights_apply, weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    ← weights_apply, weights_single, Finsupp.single_apply]
  by_cases hzy : z = y
  · subst hzy
    simp [Finsupp.single_eq_same]
  · simp [hzy, Finsupp.single_eq_of_ne hzy]

theorem map_apply_of_injective {Y : Type*} {g : X → Y} (hg : Function.Injective g)
    (σ : SignedDist R X) (x : X) :
    σ.map g (g x) = σ x := by
  classical
  rw [← weights_apply, weights_map, Finsupp.mapDomain_apply_of_injective hg, weights_apply]

theorem map_apply_fintype {Y : Type*} [Fintype X] [DecidableEq Y] (g : X → Y)
    (σ : SignedDist R X) (y : Y) :
    σ.map g y = ∑ x with g x = y, σ x := by
  classical
  rw [← weights_apply, weights_map, Finsupp.mapDomain_fintype, FunLike.coe_sum,
    Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finsupp.single_apply, weights_apply]
  exact if_congr eq_comm rfl rfl

instance [Unique X] : Unique (SignedDist R X) where
  default := single default
  uniq σ := by
    ext x
    rw [Unique.eq_default x, single_apply, ite_eq_left rfl]
    simpa [Fintype.sum_unique] using σ.sum_fintype

end AddCommMonoidOne

section Semiring

variable {R : Type*} [Semiring R] {X Y Z : Type*}

private lemma sum_smul_weights (r : R) (w : Y →₀ R) :
    (r • w).sum (fun _ s ↦ s) = r * w.sum (fun _ s ↦ s) := by
  rw [Finsupp.sum_smul_index (fun _ ↦ rfl), ← Finsupp.mul_sum]

/-- Kleisli bind of a signed distribution `σ` along a signed channel `c : X → SignedDist R Y`. -/
def bind (σ : SignedDist R X) (c : X → SignedDist R Y) : SignedDist R Y where
  weights := σ.weights.sum fun x r ↦ r • (c x).weights
  total := by
    rw [Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simp_rw [sum_smul_weights, sum_weights, mul_one, sum_weights]

theorem bind_def (σ : SignedDist R X) (c : X → SignedDist R Y) :
    σ.bind c =
      ⟨σ.weights.sum fun x r ↦ r • (c x).weights, by
        rw [Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        simp_rw [sum_smul_weights, sum_weights, mul_one, sum_weights]⟩ := (rfl)

@[simp]
theorem weights_bind (σ : SignedDist R X) (c : X → SignedDist R Y) :
    (σ.bind c).weights = σ.weights.sum fun x r ↦ r • (c x).weights := (rfl)

theorem bind_apply (σ : SignedDist R X) (c : X → SignedDist R Y) (y : Y) :
    (σ.bind c) y = σ.weights.sum fun x r ↦ r * c x y := by
  rw [← weights_apply, weights_bind, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [smul_eq_mul]

@[simp]
theorem bind_apply_fintype [Fintype X] (σ : SignedDist R X) (c : X → SignedDist R Y) (y : Y) :
    (σ.bind c) y = ∑ x, σ x * c x y := by
  rw [bind_apply, Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem bind_congr {σ₁ σ₂ : SignedDist R X} {c₁ c₂ : X → SignedDist R Y}
    (hσ : σ₁ = σ₂) (hc : ∀ x ∈ σ₁.weights.support, c₁ x = c₂ x) :
    σ₁.bind c₁ = σ₂.bind c₂ := by
  subst hσ
  ext y
  rw [bind_apply, bind_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hc x hx]

@[simp]
theorem single_bind (x : X) (c : X → SignedDist R Y) :
    (single x).bind c = c x := by
  ext y
  simp [bind_apply]

@[simp]
theorem bind_single (σ : SignedDist R X) : σ.bind single = σ := by
  classical
  ext x
  rw [bind_apply, Finsupp.sum_eq_single x]
  · simp
  · intro a _ hax
    simp [single_apply, hax]
  · simp

theorem bind_assoc (σ : SignedDist R X) (c : X → SignedDist R Y) (d : Y → SignedDist R Z) :
    (σ.bind c).bind d = σ.bind fun x ↦ (c x).bind d := by
  ext z
  simp only [bind_apply, weights_bind]
  rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
  simp_rw [mul_assoc, ← Finsupp.mul_sum]

theorem map_bind (σ : SignedDist R X) (c : X → SignedDist R Y) (g : Y → Z) :
    (σ.bind c).map g = σ.bind fun x ↦ (c x).map g := by
  ext z
  simp only [← weights_apply, weights_map, weights_bind]
  rw [show Finsupp.mapDomain g = ⇑(Finsupp.mapDomain.addMonoidHom (M := R) g) from rfl,
    map_finsuppSum, Finsupp.sum_apply, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_smul]

theorem bind_map (σ : SignedDist R X) (g : X → Y) (c : Y → SignedDist R Z) :
    (σ.map g).bind c = σ.bind fun x ↦ c (g x) := by
  ext z
  rw [bind_apply, bind_apply, weights_map,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ ↦ by simp [add_mul])]

theorem map_eq_bind_single (σ : SignedDist R X) (g : X → Y) :
    σ.map g = σ.bind fun x ↦ single (g x) := by
  conv_lhs => rw [← bind_single σ]
  rw [map_bind]
  congr 1
  funext x
  exact map_single g x

/-- Monadic join for signed distributions. -/
def join (τ : SignedDist R (SignedDist R X)) : SignedDist R X :=
  τ.bind id

theorem join_def (τ : SignedDist R (SignedDist R X)) : join τ = τ.bind id := (rfl)

theorem join_apply (τ : SignedDist R (SignedDist R X)) (x : X) :
    τ.join x = τ.weights.sum fun σ r ↦ r * σ x :=
  bind_apply τ id x

@[simp]
theorem join_single (σ : SignedDist R X) : join (single σ) = σ :=
  single_bind σ id

@[simp]
theorem join_map_single (σ : SignedDist R X) : join (σ.map single) = σ := by
  rw [join, bind_map]
  exact bind_single σ

theorem join_join (τ : SignedDist R (SignedDist R (SignedDist R X))) :
    τ.join.join = (τ.map join).join := by
  rw [join, join, bind_assoc, join, bind_map]
  rfl

theorem map_join (τ : SignedDist R (SignedDist R X)) (g : X → Y) :
    τ.join.map g = (τ.map (·.map g)).join := by
  rw [join, map_bind, join, bind_map]
  rfl

/-- Kleisli composition `d ∘ₖ c` of signed channels. -/
def kleisliComp (d : Y → SignedDist R Z) (c : X → SignedDist R Y) (x : X) : SignedDist R Z :=
  (c x).bind d

@[simp]
theorem kleisliComp_apply (d : Y → SignedDist R Z) (c : X → SignedDist R Y) (x : X) :
    kleisliComp d c x = (c x).bind d := (rfl)

theorem kleisliComp_assoc {W : Type*} (e : Z → SignedDist R W) (d : Y → SignedDist R Z)
    (c : X → SignedDist R Y) :
    kleisliComp e (kleisliComp d c) = kleisliComp (kleisliComp e d) c := by
  funext x
  exact bind_assoc (c x) d e

@[simp]
theorem kleisliComp_single_left (c : X → SignedDist R Y) :
    kleisliComp single c = c := by
  funext x
  exact bind_single (c x)

@[simp]
theorem kleisliComp_single_right (d : Y → SignedDist R Z) :
    kleisliComp d single = d := by
  funext y
  exact single_bind y d

/-- Parallel (tensor) product of two signed distributions. -/
def prod (σ : SignedDist R X) (τ : SignedDist R Y) : SignedDist R (X × Y) :=
  σ.bind fun x ↦ τ.map fun y ↦ (x, y)

@[simp]
theorem prod_apply (σ : SignedDist R X) (τ : SignedDist R Y) (x : X) (y : Y) :
    (σ.prod τ) (x, y) = σ x * τ y := by
  classical
  rw [prod, bind_apply, Finsupp.sum_eq_single x]
  · rw [← weights_apply, weights_map,
      Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2), weights_apply,
      weights_apply]
  · intro a _ hax
    have h0 : (τ.map (fun b ↦ (a, b))) (x, y) = 0 := by
      rw [← weights_apply, weights_map]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, hb⟩ ↦ hax (congrArg Prod.fst hb)
    rw [h0, mul_zero]
  · simp

@[simp]
theorem map_fst_prod (σ : SignedDist R X) (τ : SignedDist R Y) :
    (σ.prod τ).map Prod.fst = σ := by
  rw [prod, map_bind]
  conv_rhs => rw [← bind_single σ]
  congr 1
  funext x
  rw [← map_comp]
  exact map_const τ x

@[simp]
theorem map_snd_prod (σ : SignedDist R X) (τ : SignedDist R Y) :
    (σ.prod τ).map Prod.snd = τ := by
  rw [prod, map_bind]
  ext y
  have h1 : ∀ x : X, ((τ.map fun y ↦ (x, y)).map Prod.snd) = τ := fun x ↦ by
    rw [← map_comp]
    exact map_id τ
  simp_rw [h1, bind_apply, ← Finsupp.sum_mul, sum_weights, one_mul]

/-- Left graph `σ ≫= ⟨id, c⟩` pairing samples with outputs on `X × Y`. -/
def graphRight (σ : SignedDist R X) (c : X → SignedDist R Y) : SignedDist R (X × Y) :=
  σ.bind fun x ↦ (c x).map fun y ↦ (x, y)

/-- Right graph `σ ≫= ⟨c, id⟩` pairing outputs with inputs on `Y × X`. -/
def graphLeft (σ : SignedDist R X) (c : X → SignedDist R Y) : SignedDist R (Y × X) :=
  σ.bind fun x ↦ (c x).map fun y ↦ (y, x)

@[simp]
theorem graphRight_apply (σ : SignedDist R X) (c : X → SignedDist R Y) (x : X) (y : Y) :
    σ.graphRight c (x, y) = σ x * c x y := by
  classical
  rw [graphRight, bind_apply, Finsupp.sum_eq_single x]
  · rw [← weights_apply, weights_map,
      Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2), weights_apply,
      weights_apply]
  · intro a _ hax
    have h0 : ((c a).map (fun b ↦ (a, b))) (x, y) = 0 := by
      rw [← weights_apply, weights_map]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, hb⟩ ↦ hax (congrArg Prod.fst hb)
    rw [h0, mul_zero]
  · simp

@[simp]
theorem graphLeft_apply (σ : SignedDist R X) (c : X → SignedDist R Y) (y : Y) (x : X) :
    σ.graphLeft c (y, x) = σ x * c x y := by
  classical
  rw [graphLeft, bind_apply, Finsupp.sum_eq_single x]
  · rw [← weights_apply, weights_map,
      Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1), weights_apply,
      weights_apply]
  · intro a _ hax
    have h0 : ((c a).map (fun b ↦ (b, a))) (y, x) = 0 := by
      rw [← weights_apply, weights_map]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, hb⟩ ↦ hax (congrArg Prod.snd hb)
    rw [h0, mul_zero]
  · simp

theorem map_swap_graphRight (σ : SignedDist R X) (c : X → SignedDist R Y) :
    (σ.graphRight c).map Prod.swap = σ.graphLeft c := by
  rw [graphRight, map_bind, graphLeft]
  congr 1
  funext x
  rw [← map_comp]
  rfl

/-- Uniform signed distribution on a finite nonempty type `X`. -/
def uniform (R : Type*) [DivisionRing R] [CharZero R] (X : Type*) [Fintype X] [Nonempty X] :
    SignedDist R X where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card X : R)⁻¹
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Nat.cast_ne_zero (R := R).mpr Fintype.card_ne_zero]

@[simp]
theorem uniform_apply (R : Type*) [DivisionRing R] [CharZero R] (X : Type*) [Fintype X]
    [Nonempty X] (x : X) :
    uniform R X x = (Fintype.card X : R)⁻¹ := (rfl)

end Semiring

/-! ### Strong affinity fails for `SignedDist` -/

section Affinity

/-- In contrast to `Convexity.StdSimplex`, the signed-distribution monad fails strong affinity
over every nontrivial ring `R`: `1|false,false⟩ - 1|false,true⟩ + 1|true,true⟩` has first
marginal `1|true⟩` and second marginal `1|false⟩`, yet is not supported on `{true} × Bool`. -/
theorem not_stronglyAffine (R : Type*) [Ring R] [Nontrivial R] :
    ∃ σ : SignedDist R (Bool × Bool),
      σ.map Prod.fst = single true ∧
      σ.map Prod.snd = single false ∧
      σ ≠ (σ.map Prod.snd).map (fun y ↦ (true, y)) := by
  let w : (Bool × Bool) →₀ R :=
    Finsupp.single (false, false) 1 - Finsupp.single (false, true) 1 +
      Finsupp.single (true, true) 1
  have htot : w.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [w, Fintype.sum_prod_type]
  let σ : SignedDist R (Bool × Bool) := ⟨w, htot⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · ext b
    rw [map_apply_fintype, single_apply]
    cases b <;>
      simp [← weights_apply, σ, w, Finset.sum_filter, Fintype.sum_prod_type]
  · ext b
    rw [map_apply_fintype, single_apply]
    cases b <;>
      simp [← weights_apply, σ, w, Finset.sum_filter, Fintype.sum_prod_type]
  · intro h
    have h0 := congrArg (fun τ : SignedDist R (Bool × Bool) ↦ τ (false, false)) h
    have hL : σ (false, false) = 1 := by simp [← weights_apply, σ, w]
    have hR : ((σ.map Prod.snd).map (fun y ↦ (true, y))) (false, false) = 0 := by
      rw [← weights_apply, weights_map]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    rw [hL, hR] at h0
    exact one_ne_zero h0

end Affinity

end SignedDist

end ProbabilityTheory

/-! ### Embedding `Convexity.StdSimplex` into `SignedDist` -/

namespace Convexity.StdSimplex

open ProbabilityTheory

section Embedding

variable {R : Type*} [PartialOrder R] [Semiring R] {X Y : Type*}

/-- View an unsigned discrete probability distribution `StdSimplex R X` as a signed
distribution. -/
def toSignedDist (ω : StdSimplex R X) : SignedDist R X :=
  ⟨ω.weights, ω.total⟩

@[simp]
theorem toSignedDist_apply (ω : StdSimplex R X) (x : X) :
    ω.toSignedDist x = ω.weights x := (rfl)

theorem toSignedDist_injective :
    Function.Injective (toSignedDist (R := R) (X := X)) := fun ω₁ ω₂ h ↦ by
  ext x
  exact congrArg (fun σ : SignedDist R X ↦ σ x) h

@[simp]
theorem toSignedDist_single [IsStrictOrderedRing R] (x : X) :
    (single (R := R) x).toSignedDist = SignedDist.single x := by
  ext y
  rw [toSignedDist_apply, weights_single, ← SignedDist.weights_apply, SignedDist.weights_single]

@[simp]
theorem toSignedDist_map [IsStrictOrderedRing R] (ω : StdSimplex R X) (g : X → Y) :
    (ω.map g).toSignedDist = ω.toSignedDist.map g := by
  ext y
  rw [toSignedDist_apply, weights_map, ← SignedDist.weights_apply,
    SignedDist.weights_map]
  rfl

@[simp]
theorem toSignedDist_join [IsStrictOrderedRing R] (τ : StdSimplex R (StdSimplex R X)) :
    τ.join.toSignedDist = (τ.toSignedDist.map toSignedDist).join := by
  ext x
  rw [toSignedDist_apply, weights_join, Finsupp.sum_apply,
    SignedDist.join, SignedDist.bind_map, SignedDist.bind_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp [smul_eq_mul]

/-- Unsigned distributions satisfy strong affinity: if the first marginal of `ω` on `X × Y` is
the point mass at `x₀`, then `ω` is concentrated on `{x₀} × Y`. -/
theorem eq_map_pair_of_map_fst_eq_single
    {R' : Type*} [Ring R'] [LinearOrder R'] [IsStrictOrderedRing R']
    (ω : StdSimplex R' (X × Y)) {x₀ : X} (h : ω.map Prod.fst = .single x₀) :
    ω = (ω.map Prod.snd).map fun y ↦ (x₀, y) := by
  classical
  have hzero : ∀ x y, x ≠ x₀ → ω.weights (x, y) = 0 := by
    intro x y hne
    have hsum_eq : (ω.map Prod.fst).weights x = 0 := by
      rw [h, weights_single, Finsupp.single_eq_of_ne hne]
    have hpos : (ω.weights.sum fun p r ↦ if p.1 = x then r else 0) = 0 := by
      simpa [weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
        Finsupp.single_apply, eq_comm] using hsum_eq
    by_contra hne0
    have hmem : (x, y) ∈ ω.weights.support := Finsupp.mem_support_iff.mpr hne0
    have hterm : (if (x, y).1 = x then ω.weights (x, y) else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ by
        dsimp only
        split_ifs
        · exact ω.weights_nonneg p
        · exact le_rfl).mp hpos (x, y) hmem
    rw [ite_eq_left rfl] at hterm
    exact hne0 hterm
  ext ⟨x, y⟩
  by_cases hx : x = x₀
  · rcases hx with rfl
    rw [weights_map,
      Finsupp.mapDomain_apply_of_injective (fun _ _ hp ↦ (Prod.ext_iff.mp hp).2),
      weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
    rw [Finsupp.sum_eq_single (x, y)]
    · simp
    · rintro ⟨a, b⟩ _ hne
      by_cases hb : b = y
      · rcases hb with rfl
        have ha : a ≠ x := fun hax ↦ hne (Prod.ext hax rfl)
        simp [hzero a b ha]
      · simp [hb]
    · intro hn
      simp
  · rw [hzero x y hx, weights_map]
    exact (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, hb⟩ ↦ hx (congrArg Prod.fst hb).symm).symm

end Embedding

end Convexity.StdSimplex

namespace ProbabilityTheory

/-! ### Cho–Jacobs Bayesian inversion (dagger) on signed channels -/

section Dagger

variable {R : Type*} [CommSemiring R] {X Y : Type*}

/-- `d : Y → SignedDist R X` is a Bayesian inversion (dagger) of `c : X → SignedDist R Y` with
respect to a prior `π : SignedDist R X` when the paired joint distributions on `X × Y` agree:
`π ≫= ⟨id, c⟩ = (π ≫= c) ≫= ⟨d, id⟩`. -/
def IsSignedDagger (c : X → SignedDist R Y) (π : SignedDist R X)
    (d : Y → SignedDist R X) : Prop :=
  π.graphRight c = (π.bind c).graphLeft d

theorem isSignedDagger_iff (c : X → SignedDist R Y) (π : SignedDist R X)
    (d : Y → SignedDist R X) :
    IsSignedDagger c π d ↔ ∀ x y, π x * c x y = (π.bind c) y * d y x := by
  rw [IsSignedDagger, SignedDist.ext_iff, Prod.forall]
  simp only [SignedDist.graphRight_apply, SignedDist.graphLeft_apply]

end Dagger

section DaggerField

variable {R : Type*} [Field R] {X Y : Type*} [Fintype X]

/-- Explicit Cho–Jacobs Bayesian inversion formula for a channel `c : X → SignedDist R Y` and
prior `π : SignedDist R X` at outputs `y` where `(π.bind c) y ≠ 0`. -/
def signedDagger (c : X → SignedDist R Y) (π : SignedDist R X)
    (hsupp : ∀ y, (π.bind c) y ≠ 0) (y : Y) : SignedDist R X where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ (π x * c x y) / (π.bind c) y
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div,
      ← SignedDist.bind_apply_fintype]
    exact div_self (hsupp y)

@[simp]
theorem signedDagger_apply (c : X → SignedDist R Y) (π : SignedDist R X)
    (hsupp : ∀ y, (π.bind c) y ≠ 0) (y : Y) (x : X) :
    signedDagger c π hsupp y x = (π x * c x y) / (π.bind c) y := by
  rw [← SignedDist.weights_apply, signedDagger]
  simp

theorem isSignedDagger_signedDagger (c : X → SignedDist R Y) (π : SignedDist R X)
    (hsupp : ∀ y, (π.bind c) y ≠ 0) :
    IsSignedDagger c π (signedDagger c π hsupp) := by
  rw [isSignedDagger_iff]
  intro x y
  rw [signedDagger_apply, mul_div_cancel₀ _ (hsupp y)]

theorem eq_signedDagger_of_isSignedDagger (c : X → SignedDist R Y) (π : SignedDist R X)
    (hsupp : ∀ y, (π.bind c) y ≠ 0) {d : Y → SignedDist R X} (hd : IsSignedDagger c π d) :
    d = signedDagger c π hsupp := by
  funext y
  ext x
  rw [signedDagger_apply, eq_div_iff (hsupp y), mul_comm (d y x)]
  exact ((isSignedDagger_iff c π d).mp hd x y).symm

end DaggerField


end ProbabilityTheory
