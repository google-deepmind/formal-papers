module

public import PaperLib.Algebra.LieSuperalgebra.Connection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lagrangian (`T*` and `Π T*`) Extensions of Lie Superalgebras

Foundational theory of Chevalley–Eilenberg super `2`-cocycles, cyclic `2`-cocycles, `T*`- and
`Π T*`-extensions (Lagrangian extensions) of Lie superalgebras equipped with torsion-free flat
connections, quotient connections associated with Lagrangian ideals, and the structural equivalence
between strongly polarized orthosymplectic (respectively periplectic) quasi-Frobenius Lie
superalgebras and `T*`-extensions (respectively `Π T*`-extensions), proved under standard Lean
axioms.

## Main declarations

- `LieSuperalgebra.IsSuperTwoCocycle`, `LieSuperalgebra.IsCyclicTwoCocycle`,
  `LieSuperalgebra.tStarGrading`, `LieSuperalgebra.instDecompositionTStarGrading`,
  `LieSuperalgebra.piTStarGrading`, `LieSuperalgebra.instDecompositionPiTStarGrading`.
- `LieSuperalgebra.tStarForm`, `LieSuperalgebra.isOrthosymplecticForm_tStarForm`,
  `LieSuperalgebra.piTStarForm`, `LieSuperalgebra.isPeriplecticForm_piTStarForm`,
  `LieSuperalgebra.tStarLieSuperalgebra`, `LieSuperalgebra.piTStarLieSuperalgebra`.
- `LieSuperalgebra.isClosedSuperForm_tStarForm_iff`,
  `LieSuperalgebra.isClosedSuperForm_piTStarForm_iff`,
  `LieSuperalgebra.tStar_isStronglyPolarizedOrthosymplectic`,
  `LieSuperalgebra.piTStar_isStronglyPolarizedPeriplectic`.
- `LieSuperalgebra.IsGradedLieSuperIso`, `LieSuperalgebra.IsStronglyPolarizedQFIso`,
  `LieSuperalgebra.quotGrading`, `LieSuperalgebra.decompositionQuotGrading`,
  `LieSuperalgebra.quotLieSuperalgebra`, `LieSuperalgebra.quotPairing`,
  `LieSuperalgebra.quotConnection`, `LieSuperalgebra.isTorsionFreeFlat_quotConnection`.
- `LieSuperalgebra.tStar_converse`, `LieSuperalgebra.piTStar_converse`,
  `LieSuperalgebra.abelianLieSuperalgebra`,
  `LieSuperalgebra.trivialTStar_isStronglyPolarizedOrthosymplectic`,
  `LieSuperalgebra.trivialPiTStar_isStronglyPolarizedPeriplectic`.

## References

* Sofiane Bouarroudj, Ana-Maria Radu, *Lagrangian extensions and left symmetric structures on
  the four-dimensional real Lie superalgebras*, arXiv:2410.01520 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmod2_add_one_ne_self (a : ZMod 2) : a + 1 ≠ a := by
  rcases eq_zero_or_eq_one a with rfl | rfl <;> decide
private lemma units_cancel_left (x y : ℤˣ) : x * (y * x) = y := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> simp
private lemma units_mul_cancel_left (x y : ℤˣ) : x * (x * y) = y := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> simp
private lemma ks_adj_cancel (a b c : ZMod 2) :
    koszulSign a b * (koszulSign b a * koszulSign b c) = koszulSign b c :=
  (koszulSign_comm b a).symm ▸ units_mul_cancel_left (koszulSign a b) (koszulSign b c)
private lemma proj_add_proj_add_one {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] (i : ZMod 2) (x : V) :
    proj 𝒱 i x + proj 𝒱 (i + 1) x = x := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simp
  · rw [zmod2_one_add_one, add_comm]; exact proj_zero_add_proj_one 𝒱 x
private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma map_units_smul_equiv {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (u : ℤˣ) (x : M) : e (u • x) = u • e x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma units_smul_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx
private lemma mkQ_eq_zero_of_mem {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    {A : Submodule R L} {a : L} (ha : a ∈ A) : A.mkQ a = 0 :=
  (Submodule.Quotient.mk_eq_zero A).mpr ha
private lemma eq_zero_of_forall_dual_eq_zero {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    {u : H} (hu : ∀ ξ : Module.Dual K H, ξ u = 0) : u = 0 := by
  let b := Module.Basis.ofVectorSpace K H; apply b.repr.injective; ext i
  simpa only [Module.Basis.coord_apply, map_zero, zero_apply] using hu (b.coord i)

/-! ### Super `2`-cocycles and cyclic `2`-cocycles -/

section SuperTwoCocycle
variable {R H V : Type*} [CommRing R] [AddCommGroup H] [Module R H]
variable [AddCommGroup V] [Module R V]
variable (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ] [LieSuperalgebra R ℋ]
variable (𝒱 : ZMod 2 → Submodule R V)

/-- A super `2`-cocycle `α : H →ₗ[R] H →ₗ[R] V` with values in a graded representation `(V, 𝒱, ρ)`
of `(H, ℋ)` is an even super-skew-symmetric bilinear map satisfying the Chevalley–Eilenberg
`2`-cocycle identity on homogeneous triples. -/
def IsSuperTwoCocycle (ρ : H →ₗ[R] Module.End R V) (α : H →ₗ[R] H →ₗ[R] V) : Prop :=
  (∀ ⦃i j : ZMod 2⦄ ⦃u v : H⦄, u ∈ ℋ i → v ∈ ℋ j → α u v ∈ 𝒱 (i + j)) ∧
    (∀ ⦃i j : ZMod 2⦄ ⦃u v : H⦄, u ∈ ℋ i → v ∈ ℋ j → α u v = -(koszulSign i j • α v u)) ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃u v w : H⦄, u ∈ ℋ i → v ∈ ℋ j → w ∈ ℋ k →
      koszulSign i k • (ρ u (α v w) - α (bracket ℋ u v) w) +
        koszulSign j i • (ρ v (α w u) - α (bracket ℋ v w) u) +
        koszulSign k j • (ρ w (α u v) - α (bracket ℋ w u) v) = 0)
theorem isSuperTwoCocycle_def (ρ : H →ₗ[R] Module.End R V) (α : H →ₗ[R] H →ₗ[R] V) :
    IsSuperTwoCocycle ℋ 𝒱 ρ α =
      ((∀ ⦃i j : ZMod 2⦄ ⦃u v : H⦄, u ∈ ℋ i → v ∈ ℋ j → α u v ∈ 𝒱 (i + j)) ∧
        (∀ ⦃i j : ZMod 2⦄ ⦃u v : H⦄, u ∈ ℋ i → v ∈ ℋ j → α u v = -(koszulSign i j • α v u)) ∧
        (∀ ⦃i j k : ZMod 2⦄ ⦃u v w : H⦄, u ∈ ℋ i → v ∈ ℋ j → w ∈ ℋ k →
          koszulSign i k • (ρ u (α v w) - α (bracket ℋ u v) w) +
            koszulSign j i • (ρ v (α w u) - α (bracket ℋ v w) u) +
            koszulSign k j • (ρ w (α u v) - α (bracket ℋ w u) v) = 0)) := by rfl
@[simp, grind =] theorem isSuperTwoCocycle_iff {ρ : H →ₗ[R] Module.End R V}
    {α : H →ₗ[R] H →ₗ[R] V} : IsSuperTwoCocycle ℋ 𝒱 ρ α ↔
      (∀ (i j : ZMod 2) (u v : H), u ∈ ℋ i → v ∈ ℋ j → α u v ∈ 𝒱 (i + j)) ∧
        (∀ (i j : ZMod 2) (u v : H), u ∈ ℋ i → v ∈ ℋ j → α u v = -(koszulSign i j • α v u)) ∧
        (∀ (i j k : ZMod 2) (u v w : H), u ∈ ℋ i → v ∈ ℋ j → w ∈ ℋ k →
          koszulSign i k • (ρ u (α v w) - α (bracket ℋ u v) w) +
            koszulSign j i • (ρ v (α w u) - α (bracket ℋ v w) u) +
            koszulSign k j • (ρ w (α u v) - α (bracket ℋ w u) v) = 0) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ _ _ hu hv ↦ h1 hu hv, fun _ _ _ _ hu hv ↦ h2 hu hv,
      fun _ _ _ _ _ _ hu hv hw ↦ h3 hu hv hw⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ _ _ hu hv ↦ h1 _ _ _ _ hu hv, fun _ _ _ _ hu hv ↦ h2 _ _ _ _ hu hv,
      fun _ _ _ _ _ _ hu hv hw ↦ h3 _ _ _ _ _ _ hu hv hw⟩⟩
theorem isSuperTwoCocycle_zero (ρ : H →ₗ[R] Module.End R V) :
    IsSuperTwoCocycle ℋ 𝒱 ρ (0 : H →ₗ[R] H →ₗ[R] V) :=
  ⟨fun _ _ _ _ _ _ ↦ zero_mem _, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
end SuperTwoCocycle

section SuperTwoCocycleDot
variable {R H V : Type*} [CommRing R] [AddCommGroup H] [Module R H]
variable [AddCommGroup V] [Module R V] {ℋ : ZMod 2 → Submodule R H} [DirectSum.Decomposition ℋ]
variable [LieSuperalgebra R ℋ] {𝒱 : ZMod 2 → Submodule R V}
theorem IsSuperTwoCocycle.apply_mem {ρ : H →ₗ[R] Module.End R V} {α : H →ₗ[R] H →ₗ[R] V}
    (h : IsSuperTwoCocycle ℋ 𝒱 ρ α) {i j : ZMod 2} {u v : H} (hu : u ∈ ℋ i) (hv : v ∈ ℋ j) :
    α u v ∈ 𝒱 (i + j) := h.1 hu hv
theorem IsSuperTwoCocycle.skew {ρ : H →ₗ[R] Module.End R V} {α : H →ₗ[R] H →ₗ[R] V}
    (h : IsSuperTwoCocycle ℋ 𝒱 ρ α) {i j : ZMod 2} {u v : H} (hu : u ∈ ℋ i) (hv : v ∈ ℋ j) :
    α u v = -(koszulSign i j • α v u) := h.2.1 hu hv
theorem IsSuperTwoCocycle.cocycle {ρ : H →ₗ[R] Module.End R V} {α : H →ₗ[R] H →ₗ[R] V}
    (h : IsSuperTwoCocycle ℋ 𝒱 ρ α) {i j k : ZMod 2} {u v w : H}
    (hu : u ∈ ℋ i) (hv : v ∈ ℋ j) (hw : w ∈ ℋ k) :
    koszulSign i k • (ρ u (α v w) - α (bracket ℋ u v) w) +
      koszulSign j i • (ρ v (α w u) - α (bracket ℋ v w) u) +
      koszulSign k j • (ρ w (α u v) - α (bracket ℋ w u) v) = 0 := h.2.2 hu hv hw
end SuperTwoCocycleDot

section CyclicTwoCocycle
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] (ℋ : ZMod 2 → Submodule R H)

/-- A dual-valued bilinear map `α : H →ₗ[R] H →ₗ[R] Module.Dual R H` is cyclic if
`(-1)^{ik} α(u, v)(w) + (-1)^{kj} α(w, u)(v) + (-1)^{ji} α(v, w)(u) = 0` for all homogeneous
`u ∈ ℋ i`, `v ∈ ℋ j`, `w ∈ ℋ k`. -/
def IsCyclicTwoCocycle (α : H →ₗ[R] H →ₗ[R] Module.Dual R H) : Prop :=
  ∀ ⦃i j k : ZMod 2⦄ ⦃u v w : H⦄, u ∈ ℋ i → v ∈ ℋ j → w ∈ ℋ k →
    koszulSign i k • α u v w + koszulSign k j • α w u v + koszulSign j i • α v w u = 0
theorem isCyclicTwoCocycle_def (α : H →ₗ[R] H →ₗ[R] Module.Dual R H) :
    IsCyclicTwoCocycle ℋ α = (∀ ⦃i j k : ZMod 2⦄ ⦃u v w : H⦄, u ∈ ℋ i → v ∈ ℋ j → w ∈ ℋ k →
      koszulSign i k • α u v w + koszulSign k j • α w u v + koszulSign j i • α v w u = 0) := by rfl
@[simp, grind =] theorem isCyclicTwoCocycle_iff {α : H →ₗ[R] H →ₗ[R] Module.Dual R H} :
    IsCyclicTwoCocycle ℋ α ↔ ∀ (i j k : ZMod 2) (u v w : H), u ∈ ℋ i → v ∈ ℋ j → w ∈ ℋ k →
      koszulSign i k • α u v w + koszulSign k j • α w u v + koszulSign j i • α v w u = 0 :=
  ⟨fun h _ _ _ _ _ _ hu hv hw ↦ h hu hv hw, fun h _ _ _ _ _ _ hu hv hw ↦ h _ _ _ _ _ _ hu hv hw⟩
theorem isCyclicTwoCocycle_zero :
    IsCyclicTwoCocycle ℋ (0 : H →ₗ[R] H →ₗ[R] Module.Dual R H) := fun _ _ _ _ _ _ _ _ _ ↦ by simp
end CyclicTwoCocycle

/-! ### `T*` and `Π T*` gradings and canonical forms -/

section ProductGradingsAndForms
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The `ZMod 2`-grading on `H × Module.Dual R H` for a `T*`-extension:
`(tStarGrading ℋ i) = (ℋ i) × (dualGrading ℋ i)`. -/
def tStarGrading (ℋ : ZMod 2 → Submodule R H) (i : ZMod 2) :
    Submodule R (H × Module.Dual R H) := (ℋ i).prod (dualGrading ℋ i)
theorem tStarGrading_def (ℋ : ZMod 2 → Submodule R H) (i : ZMod 2) :
    tStarGrading ℋ i = (ℋ i).prod (dualGrading ℋ i) := by rfl
@[simp, grind =] theorem mem_tStarGrading_iff {ℋ : ZMod 2 → Submodule R H} {i : ZMod 2}
    {x : H × Module.Dual R H} : x ∈ tStarGrading ℋ i ↔ x.1 ∈ ℋ i ∧ x.2 ∈ dualGrading ℋ i := by rfl

/-- The `ZMod 2`-grading on `H × Module.Dual R H` for a `Π T*`-extension:
`(piTStarGrading ℋ i) = (ℋ i) × (piDualGrading ℋ i)`. -/
def piTStarGrading (ℋ : ZMod 2 → Submodule R H) (i : ZMod 2) :
    Submodule R (H × Module.Dual R H) := (ℋ i).prod (piDualGrading ℋ i)
theorem piTStarGrading_def (ℋ : ZMod 2 → Submodule R H) (i : ZMod 2) :
    piTStarGrading ℋ i = (ℋ i).prod (piDualGrading ℋ i) := by rfl
@[simp, grind =] theorem mem_piTStarGrading_iff {ℋ : ZMod 2 → Submodule R H} {i : ZMod 2}
    {x : H × Module.Dual R H} :
    x ∈ piTStarGrading ℋ i ↔ x.1 ∈ ℋ i ∧ x.2 ∈ piDualGrading ℋ i := by rfl

private lemma prodDecomp_right_inv {V : Type*} [AddCommGroup V] [Module R V]
    (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (𝒢 : ZMod 2 → Submodule R (H × V)) (h𝒢 : ∀ i x, x ∈ 𝒢 i ↔ x.1 ∈ ℋ i ∧ x.2 ∈ 𝒱 i)
    (p : ∀ i, (H × V) →ₗ[R] ↥(𝒢 i)) (hp : ∀ i x, (p i x : H × V) = (proj ℋ i x.1, proj 𝒱 i x.2)) :
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(𝒢 i)) 0).comp (p 0) +
        (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(𝒢 i)) 1).comp (p 1)).comp
      (DirectSum.coeLinearMap 𝒢) = LinearMap.id :=
  DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
      LinearMap.id_apply]; have hx := (h𝒢 i x.val).mp x.property
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [show p 0 x.val = x from Subtype.ext (by
            rw [hp, proj_of_mem_same ℋ hx.1, proj_of_mem_same 𝒱 hx.2]),
        show p 1 x.val = 0 from Subtype.ext (by
            rw [hp, proj_of_mem_ne ℋ hx.1 zmod2_zero_ne_one,
              proj_of_mem_ne 𝒱 hx.2 zmod2_zero_ne_one]; rfl), map_zero, add_zero]
    · rw [show p 0 x.val = 0 from Subtype.ext (by
            rw [hp, proj_of_mem_ne ℋ hx.1 zmod2_one_ne_zero,
              proj_of_mem_ne 𝒱 hx.2 zmod2_one_ne_zero]; rfl),
        show p 1 x.val = x from Subtype.ext (by
            rw [hp, proj_of_mem_same ℋ hx.1, proj_of_mem_same 𝒱 hx.2]), map_zero, zero_add]

private lemma proj_prod_grading_apply {V : Type*} [AddCommGroup V] [Module R V]
    (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]
    (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (𝒢 : ZMod 2 → Submodule R (H × V)) [DirectSum.Decomposition 𝒢]
    (h𝒢 : ∀ i x, x ∈ 𝒢 i ↔ x.1 ∈ ℋ i ∧ x.2 ∈ 𝒱 i) (i : ZMod 2) (x : H × V) :
    proj 𝒢 i x = (proj ℋ i x.1, proj 𝒱 i x.2) := by
  have h0 : (proj ℋ 0 x.1, proj 𝒱 0 x.2) ∈ 𝒢 0 := (h𝒢 0 _).mpr ⟨proj_mem _ _ _, proj_mem _ _ _⟩
  have h1 : (proj ℋ 1 x.1, proj 𝒱 1 x.2) ∈ 𝒢 1 := (h𝒢 1 _).mpr ⟨proj_mem _ _ _, proj_mem _ _ _⟩
  conv_lhs => rw [show x = (proj ℋ 0 x.1, proj 𝒱 0 x.2) + (proj ℋ 1 x.1, proj 𝒱 1 x.2) from
    Prod.ext (proj_zero_add_proj_one ℋ x.1).symm (proj_zero_add_proj_one 𝒱 x.2).symm, map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same 𝒢 h0, proj_of_mem_ne 𝒢 h1 zmod2_one_ne_zero, add_zero]
  · rw [proj_of_mem_ne 𝒢 h0 zmod2_zero_ne_one, proj_of_mem_same 𝒢 h1, zero_add]

instance instDecompositionTStarGrading (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ] :
    DirectSum.Decomposition (tStarGrading ℋ) :=
  let p (i : ZMod 2) : (H × Module.Dual R H) →ₗ[R] ↥(tStarGrading ℋ i) :=
    { toFun := fun x ↦ ⟨(proj ℋ i x.1, proj (dualGrading ℋ) i x.2),
        mem_tStarGrading_iff.mpr ⟨proj_mem _ _ _, proj_mem _ _ _⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  DirectSum.Decomposition.ofLinearMap (tStarGrading ℋ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(tStarGrading ℋ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(tStarGrading ℋ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ Prod.ext (by simp [p, proj_zero_add_proj_one])
      (by simp [p, proj_zero_add_proj_one]))
    (by
      exact prodDecomp_right_inv ℋ (dualGrading ℋ) (tStarGrading ℋ)
        (fun _ _ ↦ mem_tStarGrading_iff) p (fun _ _ ↦ rfl))
@[simp, grind =] theorem proj_tStarGrading_apply (ℋ : ZMod 2 → Submodule R H)
    [DirectSum.Decomposition ℋ] (i : ZMod 2) (x : H × Module.Dual R H) :
    proj (tStarGrading ℋ) i x = (proj ℋ i x.1, proj (dualGrading ℋ) i x.2) :=
  proj_prod_grading_apply ℋ (dualGrading ℋ) (tStarGrading ℋ) (fun _ _ ↦ mem_tStarGrading_iff) i x

instance instDecompositionPiTStarGrading (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ] :
    DirectSum.Decomposition (piTStarGrading ℋ) :=
  let p (i : ZMod 2) : (H × Module.Dual R H) →ₗ[R] ↥(piTStarGrading ℋ i) :=
    { toFun := fun x ↦ ⟨(proj ℋ i x.1, proj (piDualGrading ℋ) i x.2),
        mem_piTStarGrading_iff.mpr ⟨proj_mem _ _ _, proj_mem _ _ _⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  DirectSum.Decomposition.ofLinearMap (piTStarGrading ℋ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(piTStarGrading ℋ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(piTStarGrading ℋ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ Prod.ext (by simp [p, proj_zero_add_proj_one])
      (by simp [p, proj_zero_add_proj_one]))
    (by
      exact prodDecomp_right_inv ℋ (piDualGrading ℋ) (piTStarGrading ℋ)
        (fun _ _ ↦ mem_piTStarGrading_iff) p (fun _ _ ↦ rfl))
@[simp, grind =] theorem proj_piTStarGrading_apply (ℋ : ZMod 2 → Submodule R H)
    [DirectSum.Decomposition ℋ] (i : ZMod 2) (x : H × Module.Dual R H) :
    proj (piTStarGrading ℋ) i x = (proj ℋ i x.1, proj (piDualGrading ℋ) i x.2) :=
  proj_prod_grading_apply ℋ (piDualGrading ℋ) (piTStarGrading ℋ)
    (fun _ _ ↦ mem_piTStarGrading_iff) i x

/-- The canonical even bilinear form on `H × Module.Dual R H`, satisfying
`tStarForm ℋ (u, ξ) (v, ζ) = ξ v - ζ (parityInvolution ℋ u)` and on homogeneous pairs
`tStarForm ℋ (u, ξ) (v, ζ) = ξ v - (-1)^{ij} ζ u`. -/
def tStarForm (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ] :
    LinearMap.BilinForm R (H × Module.Dual R H) :=
  LinearMap.mk₂ R (fun x y ↦ x.2 y.1 - y.2 (parityInvolution ℋ x.1))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ ↦ by simp [mul_sub])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ ↦ by simp [mul_sub])
@[simp, grind =] theorem tStarForm_apply (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]
    (x y : H × Module.Dual R H) : tStarForm ℋ x y = x.2 y.1 - y.2 (parityInvolution ℋ x.1) := by rfl
theorem tStarForm_apply_of_mem (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]
    {i j : ZMod 2} {x y : H × Module.Dual R H}
    (hx : x ∈ tStarGrading ℋ i) (hy : y ∈ tStarGrading ℋ j) :
    tStarForm ℋ x y = x.2 y.1 - koszulSign i j • y.2 x.1 := by
  rw [tStarForm_apply]; have hx1 := (mem_tStarGrading_iff.mp hx).1
  have hy2 := mem_dualGrading_iff.mp (mem_tStarGrading_iff.mp hy).2
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [parityInvolution_of_mem_zero ℋ hx1]
  · simp [parityInvolution_of_mem_zero ℋ hx1]
  · simp [parityInvolution_of_mem_one ℋ hx1, hy2.apply_eq_zero hx1 zmod2_one_ne_zero]
  · simp [parityInvolution_of_mem_one ℋ hx1]

/-- The canonical odd bilinear form on `H × Module.Dual R H`, given by
`piTStarForm ℋ (u, ξ) (v, ζ) = ξ v - ζ u` and agreeing with `ξ v - (-1)^{ij} ζ u` on homogeneous
pairs in `piTStarGrading ℋ`. -/
def piTStarForm (_ℋ : ZMod 2 → Submodule R H) : LinearMap.BilinForm R (H × Module.Dual R H) :=
  LinearMap.mk₂ R (fun x y ↦ x.2 y.1 - y.2 x.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ ↦ by simp [mul_sub])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ ↦ by simp [mul_sub])
@[simp, grind =] theorem piTStarForm_apply (ℋ : ZMod 2 → Submodule R H)
    (x y : H × Module.Dual R H) : piTStarForm ℋ x y = x.2 y.1 - y.2 x.1 := by rfl
theorem piTStarForm_apply_of_mem (ℋ : ZMod 2 → Submodule R H)
    {i j : ZMod 2} {x y : H × Module.Dual R H}
    (hx : x ∈ piTStarGrading ℋ i) (hy : y ∈ piTStarGrading ℋ j) :
    piTStarForm ℋ x y = x.2 y.1 - koszulSign i j • y.2 x.1 := by
  rw [piTStarForm_apply]; have hx1 := (mem_piTStarGrading_iff.mp hx).1
  have hy2 := mem_piDualGrading_iff.mp (mem_piTStarGrading_iff.mp hy).2
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp
  · simp
  · simp
  · rw [zmod2_one_add_one] at hy2; rw [hy2.apply_eq_zero hx1 zmod2_one_ne_zero, smul_zero]
end ProductGradingsAndForms

/-- Over any field `K`, `tStarForm ℋ` is an orthosymplectic form on `tStarGrading ℋ`. -/
theorem isOrthosymplecticForm_tStarForm {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (ℋ : ZMod 2 → Submodule K H) [DirectSum.Decomposition ℋ] :
    IsOrthosymplecticForm (tStarGrading ℋ) (tStarForm ℋ) := by
  rw [isOrthosymplecticForm_iff]
  refine ⟨isHomogeneousBilinForm_iff.mpr fun i j x y hx hy hne ↦ ?_,
    isSuperSkewBilinForm_iff.mpr fun i j x y hx hy ↦ by
      rw [tStarForm_apply_of_mem ℋ hx hy, tStarForm_apply_of_mem ℋ hy hx, smul_sub, smul_smul,
        koszulSign_comm j i, koszulSign_mul_self, one_smul, neg_sub],
    ⟨fun ⟨u, ξ⟩ h ↦ Prod.mk_eq_zero.mpr ⟨?_, LinearMap.ext fun v ↦ by
        simpa only [tStarForm_apply, LinearMap.zero_apply, sub_zero] using h (v, 0)⟩,
      fun ⟨v, ζ⟩ h ↦ Prod.mk_eq_zero.mpr ⟨eq_zero_of_forall_dual_eq_zero fun ξ ↦ by
          simpa only [tStarForm_apply, map_zero, sub_zero] using h (0, ξ),
        LinearMap.ext fun u ↦ by
          simpa only [tStarForm_apply, LinearMap.zero_apply, zero_sub, neg_eq_zero,
            parityInvolution_involutive] using h (parityInvolution ℋ u, 0)⟩⟩⟩
  · rw [tStarForm_apply_of_mem ℋ hx hy]
    have hx' := mem_tStarGrading_iff.mp hx; have hy' := mem_tStarGrading_iff.mp hy
    have hij : i ≠ j := fun h ↦ hne (by
      subst h; rcases eq_zero_or_eq_one i with rfl | rfl <;> decide)
    rw [(mem_dualGrading_iff.mp hx'.2).apply_eq_zero hy'.1 hij.symm,
      (mem_dualGrading_iff.mp hy'.2).apply_eq_zero hx'.1 hij, smul_zero, sub_zero]
  · have hp : parityInvolution ℋ u = 0 := eq_zero_of_forall_dual_eq_zero fun ζ ↦ by
      simpa only [tStarForm_apply, map_zero, zero_sub, neg_eq_zero] using h (0, ζ)
    rw [← parityInvolution_involutive ℋ u, hp, map_zero]

/-- Over any field `K`, `piTStarForm ℋ` is a periplectic form on `piTStarGrading ℋ`. -/
theorem isPeriplecticForm_piTStarForm {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (ℋ : ZMod 2 → Submodule K H) : IsPeriplecticForm (piTStarGrading ℋ) (piTStarForm ℋ) := by
  rw [isPeriplecticForm_iff]
  refine ⟨isHomogeneousBilinForm_iff.mpr fun i j x y hx hy hne ↦ ?_,
    isSuperSkewBilinForm_iff.mpr fun i j x y hx hy ↦ by
      rw [piTStarForm_apply_of_mem ℋ hx hy, piTStarForm_apply_of_mem ℋ hy hx, smul_sub, smul_smul,
        koszulSign_comm j i, koszulSign_mul_self, one_smul, neg_sub],
    ⟨fun ⟨u, ξ⟩ h ↦ Prod.mk_eq_zero.mpr ⟨eq_zero_of_forall_dual_eq_zero fun ζ ↦ by
          simpa only [piTStarForm_apply, map_zero, zero_sub, neg_eq_zero] using h (0, ζ),
        LinearMap.ext fun v ↦ by
          simpa only [piTStarForm_apply, LinearMap.zero_apply, sub_zero] using h (v, 0)⟩,
      fun ⟨v, ζ⟩ h ↦ Prod.mk_eq_zero.mpr ⟨eq_zero_of_forall_dual_eq_zero fun ξ ↦ by
          simpa only [piTStarForm_apply, map_zero, sub_zero] using h (0, ξ),
        LinearMap.ext fun u ↦ by
          simpa only [piTStarForm_apply, LinearMap.zero_apply, zero_sub, neg_eq_zero] using
            h (u, 0)⟩⟩⟩
  rw [piTStarForm_apply_of_mem ℋ hx hy]
  have hx' := mem_piTStarGrading_iff.mp hx; have hy' := mem_piTStarGrading_iff.mp hy
  have hij : i = j := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  subst hij
  rw [(mem_piDualGrading_iff.mp hx'.2).apply_eq_zero hy'.1 (zmod2_add_one_ne_self i).symm,
    (mem_piDualGrading_iff.mp hy'.2).apply_eq_zero hx'.1 (zmod2_add_one_ne_self i).symm,
    smul_zero, sub_zero]

/-! ### Semidirect `2`-cocycle extensions, `T*` and `Π T*` Lie superalgebras -/

section ExtensionLieSuperalgebra
variable {R H V : Type*} [CommRing R] [AddCommGroup H] [Module R H]
variable [AddCommGroup V] [Module R V]
variable (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ] [LieSuperalgebra R ℋ]

private def extBracket (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (ρ : H →ₗ[R] Module.End R V) (α : H →ₗ[R] H →ₗ[R] V) :
    (H × V) →ₗ[R] (H × V) →ₗ[R] (H × V) :=
  LinearMap.mk₂ R
    (fun x y ↦ (bracket ℋ x.1 y.1,
      ρ x.1 y.2 - (ρ y.1 (proj 𝒱 0 x.2) + ρ (parityInvolution ℋ y.1) (proj 𝒱 1 x.2)) + α x.1 y.1))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_add, smul_sub]))
    (fun _ _ _ ↦ Prod.ext (by simp)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp) (by simp [smul_add, smul_sub]))

private lemma extBracket_apply_of_mem (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱]
    (ρ : H →ₗ[R] Module.End R V) (α : H →ₗ[R] H →ₗ[R] V) {i j : ZMod 2} {x y : H × V}
    (hx2 : x.2 ∈ 𝒱 i) (hy1 : y.1 ∈ ℋ j) :
    extBracket ℋ 𝒱 ρ α x y =
      (bracket ℋ x.1 y.1, ρ x.1 y.2 - koszulSign i j • ρ y.1 x.2 + α x.1 y.1) := by
  refine Prod.ext rfl ?_
  change ρ x.1 y.2 - (ρ y.1 (proj 𝒱 0 x.2) + ρ (parityInvolution ℋ y.1) (proj 𝒱 1 x.2)) +
    α x.1 y.1 = _
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp [proj_of_mem_same 𝒱 hx2, proj_of_mem_ne 𝒱 hx2 zmod2_zero_ne_one]
  · rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [proj_of_mem_same 𝒱 hx2, proj_of_mem_ne 𝒱 hx2 zmod2_one_ne_zero,
        parityInvolution_of_mem_zero ℋ hy1]
    · simp [proj_of_mem_same 𝒱 hx2, proj_of_mem_ne 𝒱 hx2 zmod2_one_ne_zero,
        parityInvolution_of_mem_one ℋ hy1]

@[instance_reducible] private def mkExtLieSuperalgebra (𝒱 : ZMod 2 → Submodule R V)
    [DirectSum.Decomposition 𝒱] (𝒢 : ZMod 2 → Submodule R (H × V)) [DirectSum.Decomposition 𝒢]
    (h𝒢 : ∀ i (x : H × V), x ∈ 𝒢 i ↔ x.1 ∈ ℋ i ∧ x.2 ∈ 𝒱 i)
    (ρ : H →ₗ[R] Module.End R V) (α : H →ₗ[R] H →ₗ[R] V)
    (hρ : IsGradedLieSuperRep ℋ 𝒱 ρ) (hα : IsSuperTwoCocycle ℋ 𝒱 ρ α) :
    LieSuperalgebra R 𝒢 :=
  have hmem : ∀ ⦃p q : ZMod 2⦄ ⦃a b : H × V⦄, a ∈ 𝒢 p → b ∈ 𝒢 q →
      extBracket ℋ 𝒱 ρ α a b ∈ 𝒢 (p + q) := fun {p q a b} ha hb ↦ by
    have ha' := (h𝒢 p a).mp ha; have hb' := (h𝒢 q b).mp hb
    rw [extBracket_apply_of_mem ℋ 𝒱 ρ α ha'.2 hb'.1, h𝒢]
    refine ⟨bracket_mem_grading ha'.1 hb'.1, add_mem (sub_mem (hρ.apply_mem ha'.1 hb'.2) ?_)
      (hα.apply_mem ha'.1 hb'.1)⟩
    rw [add_comm p q]; exact units_smul_mem _ (hρ.apply_mem hb'.1 ha'.2)
  { bracket := extBracket ℋ 𝒱 ρ α
    bracket_mem_grading := hmem
    bracket_skew := fun {i j x y} hx hy ↦ by
      have hx' := (h𝒢 i x).mp hx; have hy' := (h𝒢 j y).mp hy
      rw [extBracket_apply_of_mem ℋ 𝒱 ρ α hx'.2 hy'.1,
        extBracket_apply_of_mem ℋ 𝒱 ρ α hy'.2 hx'.1]
      refine Prod.ext (bracket_skew hx'.1 hy'.1) ?_
      change ρ x.1 y.2 - koszulSign i j • ρ y.1 x.2 + α x.1 y.1 =
        -(koszulSign i j • (ρ y.1 x.2 - koszulSign j i • ρ x.1 y.2 + α y.1 x.1))
      rw [hα.skew hx'.1 hy'.1, smul_add, smul_sub, smul_smul, koszulSign_comm j i,
        koszulSign_mul_self, one_smul]; abel
    bracket_jacobi := fun {i j x y} z hx hy ↦ by
      have hx' := (h𝒢 i x).mp hx; have hy' := (h𝒢 j y).mp hy
      have hhom : ∀ {k : ZMod 2} {w : H × V}, w ∈ 𝒢 k →
          extBracket ℋ 𝒱 ρ α x (extBracket ℋ 𝒱 ρ α y w) =
            extBracket ℋ 𝒱 ρ α (extBracket ℋ 𝒱 ρ α x y) w +
              koszulSign i j • extBracket ℋ 𝒱 ρ α y (extBracket ℋ 𝒱 ρ α x w) := by
        intro k w hw; have hw' := (h𝒢 k w).mp hw
        rw [extBracket_apply_of_mem ℋ 𝒱 ρ α hx'.2 ((h𝒢 (j + k) _).mp (hmem hy hw)).1,
          extBracket_apply_of_mem ℋ 𝒱 ρ α hy'.2 hw'.1,
          extBracket_apply_of_mem ℋ 𝒱 ρ α ((h𝒢 (i + j) _).mp (hmem hx hy)).2 hw'.1,
          extBracket_apply_of_mem ℋ 𝒱 ρ α hx'.2 hy'.1,
          extBracket_apply_of_mem ℋ 𝒱 ρ α hy'.2 ((h𝒢 (i + k) _).mp (hmem hx hw)).1,
          extBracket_apply_of_mem ℋ 𝒱 ρ α hx'.2 hw'.1]
        refine Prod.ext (bracket_jacobi w.1 hx'.1 hy'.1) ?_
        change ρ x.1 (ρ y.1 w.2 - koszulSign j k • ρ w.1 y.2 + α y.1 w.1) -
            koszulSign i (j + k) • ρ (bracket ℋ y.1 w.1) x.2 + α x.1 (bracket ℋ y.1 w.1) =
          ρ (bracket ℋ x.1 y.1) w.2 -
            koszulSign (i + j) k • ρ w.1 (ρ x.1 y.2 - koszulSign i j • ρ y.1 x.2 + α x.1 y.1) +
            α (bracket ℋ x.1 y.1) w.1 +
          koszulSign i j • (ρ y.1 (ρ x.1 w.2 - koszulSign i k • ρ w.1 x.2 + α x.1 w.1) -
            koszulSign j (i + k) • ρ (bracket ℋ x.1 w.1) y.2 + α y.1 (bracket ℋ x.1 w.1))
        simp only [map_add, map_sub, map_units_smul, smul_add, smul_sub, smul_smul,
          koszulSign_add_left, koszulSign_add_right, hρ.apply_bracket w.2 hx'.1 hy'.1,
          hρ.apply_bracket y.2 hx'.1 hw'.1, hρ.apply_bracket x.2 hy'.1 hw'.1]
        have hcoc := congrArg (fun v : V ↦ koszulSign i k • v) (hα.cocycle hx'.1 hy'.1 hw'.1)
        simp only [smul_add, smul_sub, smul_smul, koszulSign_mul_self, one_smul, smul_zero] at hcoc
        have ha1 : (koszulSign i k * koszulSign j i) • ρ y.1 (α w.1 x.1) =
            -(koszulSign i j • ρ y.1 (α x.1 w.1)) := by
          rw [hα.skew hw'.1 hx'.1, map_neg, map_units_smul, smul_neg, smul_smul,
            koszulSign_comm k i, mul_right_comm, koszulSign_mul_self, one_mul, koszulSign_comm j i]
        have ha2 : (koszulSign i k * koszulSign j i) • α (bracket ℋ y.1 w.1) x.1 =
            -α x.1 (bracket ℋ y.1 w.1) := by
          rw [hα.skew hx'.1 (bracket_mem_grading hy'.1 hw'.1), neg_neg, koszulSign_add_right,
            koszulSign_comm j i]; congr 1; ac_rfl
        have ha4 : (koszulSign i k * koszulSign k j) • α (bracket ℋ w.1 x.1) y.1 =
            koszulSign i j • α y.1 (bracket ℋ x.1 w.1) := by
          rw [bracket_skew hw'.1 hx'.1, map_neg, LinearMap.neg_apply, map_units_smul,
            units_smul_linearMap_apply, hα.skew hy'.1 (bracket_mem_grading hx'.1 hw'.1),
            smul_neg, smul_neg, smul_smul, smul_smul, koszulSign_add_right, ks_adj_cancel,
            koszulSign_comm k i, mul_right_comm, koszulSign_mul_self, one_mul, koszulSign_comm k j]
        rw [ha1, ha2, ha4, koszulSign_comm k j] at hcoc
        rw [ks_adj_cancel,
          show koszulSign i j * (koszulSign j i * koszulSign j k * koszulSign i k) =
            koszulSign i k * koszulSign j k by rw [← mul_assoc, ks_adj_cancel, mul_comm],
          show koszulSign i k * koszulSign j k * koszulSign i j =
            koszulSign i j * koszulSign i k * koszulSign j k by ac_rfl]
        exact sub_eq_zero.mp (by rw [← hcoc]; abel)
      rw [← proj_zero_add_proj_one 𝒢 z]
      simp only [map_add, smul_add, hhom (proj_mem 𝒢 0 z), hhom (proj_mem 𝒢 1 z)]; abel }

/-- The `T*`-extension Lie superalgebra on `(H × Module.Dual R H, tStarGrading ℋ)` determined by
a flat connection `conn` and a `2`-cocycle `α` for `dualConnRep ℋ conn`. -/
@[instance_reducible] def tStarLieSuperalgebra (conn : H →ₗ[R] H →ₗ[R] H)
    (α : H →ₗ[R] H →ₗ[R] Module.Dual R H) (hconn : IsConnection ℋ conn) (hflat : IsFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (dualGrading ℋ) (dualConnRep ℋ conn) α) :
    LieSuperalgebra R (tStarGrading ℋ) :=
  mkExtLieSuperalgebra ℋ (dualGrading ℋ) (tStarGrading ℋ) (fun _ _ ↦ mem_tStarGrading_iff)
    (dualConnRep ℋ conn) α (isGradedLieSuperRep_dualConnRep ℋ hconn hflat) hcoc
theorem tStarLieSuperalgebra_bracket_apply_of_mem (conn : H →ₗ[R] H →ₗ[R] H)
    (α : H →ₗ[R] H →ₗ[R] Module.Dual R H) (hconn : IsConnection ℋ conn) (hflat : IsFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (dualGrading ℋ) (dualConnRep ℋ conn) α)
    {i j : ZMod 2} {x y : H × Module.Dual R H}
    (hx : x ∈ tStarGrading ℋ i) (hy : y ∈ tStarGrading ℋ j) :
    (tStarLieSuperalgebra ℋ conn α hconn hflat hcoc).bracket x y =
      (bracket ℋ x.1 y.1,
        dualConnRep ℋ conn x.1 y.2 - koszulSign i j • dualConnRep ℋ conn y.1 x.2 + α x.1 y.1) :=
  extBracket_apply_of_mem ℋ (dualGrading ℋ) (dualConnRep ℋ conn) α
    (mem_tStarGrading_iff.mp hx).2 (mem_tStarGrading_iff.mp hy).1

/-- The `Π T*`-extension Lie superalgebra on `(H × Module.Dual R H, piTStarGrading ℋ)` determined
by a flat connection `conn` and a `2`-cocycle `β` for `piDualConnRep ℋ conn`. -/
@[instance_reducible] def piTStarLieSuperalgebra (conn : H →ₗ[R] H →ₗ[R] H)
    (β : H →ₗ[R] H →ₗ[R] Module.Dual R H) (hconn : IsConnection ℋ conn) (hflat : IsFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (piDualGrading ℋ) (piDualConnRep ℋ conn) β) :
    LieSuperalgebra R (piTStarGrading ℋ) :=
  mkExtLieSuperalgebra ℋ (piDualGrading ℋ) (piTStarGrading ℋ) (fun _ _ ↦ mem_piTStarGrading_iff)
    (piDualConnRep ℋ conn) β (isGradedLieSuperRep_piDualConnRep ℋ hconn hflat) hcoc
theorem piTStarLieSuperalgebra_bracket_apply_of_mem (conn : H →ₗ[R] H →ₗ[R] H)
    (β : H →ₗ[R] H →ₗ[R] Module.Dual R H) (hconn : IsConnection ℋ conn) (hflat : IsFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (piDualGrading ℋ) (piDualConnRep ℋ conn) β)
    {i j : ZMod 2} {x y : H × Module.Dual R H}
    (hx : x ∈ piTStarGrading ℋ i) (hy : y ∈ piTStarGrading ℋ j) :
    (piTStarLieSuperalgebra ℋ conn β hconn hflat hcoc).bracket x y =
      (bracket ℋ x.1 y.1,
        piDualConnRep ℋ conn x.1 y.2 - koszulSign i j • piDualConnRep ℋ conn y.1 x.2 + β x.1 y.1) :=
  extBracket_apply_of_mem ℋ (piDualGrading ℋ) (piDualConnRep ℋ conn) β
    (mem_piTStarGrading_iff.mp hx).2 (mem_piTStarGrading_iff.mp hy).1
end ExtensionLieSuperalgebra

/-! ### Closedness characterization and forward construction (`T*` and `Π T*` theorems) -/

section ClosednessAndForward
variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
variable (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ] [LieSuperalgebra R ℋ]

private lemma isClosed_ext_iff (𝒟 : ZMod 2 → Submodule R (Module.Dual R H))
    [DirectSum.Decomposition 𝒟] (𝒢 : ZMod 2 → Submodule R (H × Module.Dual R H))
    [DirectSum.Decomposition 𝒢]
    (h𝒢 : ∀ i (x : H × Module.Dual R H), x ∈ 𝒢 i ↔ x.1 ∈ ℋ i ∧ x.2 ∈ 𝒟 i)
    (conn : H →ₗ[R] H →ₗ[R] H) (ρ : H →ₗ[R] Module.End R (Module.Dual R H))
    (α : H →ₗ[R] H →ₗ[R] Module.Dual R H) (ω : LinearMap.BilinForm R (H × Module.Dual R H))
    (htf : IsTorsionFreeFlat ℋ conn) (hρ : IsGradedLieSuperRep ℋ 𝒟 ρ)
    (hρ_eval : ∀ {i j : ZMod 2} {u : H} {ξ : Module.Dual R H} (v : H),
      u ∈ ℋ i → ξ ∈ 𝒟 j → ρ u ξ v = -(koszulSign i j • ξ (conn u v)))
    (hcoc : IsSuperTwoCocycle ℋ 𝒟 ρ α)
    (hω_eval : ∀ {i j : ZMod 2} {x y : H × Module.Dual R H},
      x ∈ 𝒢 i → y ∈ 𝒢 j → ω x y = x.2 y.1 - koszulSign i j • y.2 x.1) :
    let _ := mkExtLieSuperalgebra ℋ 𝒟 𝒢 h𝒢 ρ α hρ hcoc
    IsClosedSuperForm 𝒢 ω ↔ IsCyclicTwoCocycle ℋ α := by
  dsimp only; let _ := mkExtLieSuperalgebra ℋ 𝒟 𝒢 h𝒢 ρ α hρ hcoc
  have hbr : ∀ {i j : ZMod 2} {x y : H × Module.Dual R H}, x ∈ 𝒢 i → y ∈ 𝒢 j →
      bracket 𝒢 x y = (bracket ℋ x.1 y.1, ρ x.1 y.2 - koszulSign i j • ρ y.1 x.2 + α x.1 y.1) :=
    fun hx hy ↦ extBracket_apply_of_mem ℋ 𝒟 ρ α ((h𝒢 _ _).mp hx).2 ((h𝒢 _ _).mp hy).1
  rw [isClosedSuperForm_iff, isCyclicTwoCocycle_iff]; constructor
  · intro hcl i j k u v w hu hv hw
    have hu0 : (u, (0 : Module.Dual R H)) ∈ 𝒢 i := (h𝒢 i _).mpr ⟨hu, zero_mem _⟩
    have hv0 : (v, (0 : Module.Dual R H)) ∈ 𝒢 j := (h𝒢 j _).mpr ⟨hv, zero_mem _⟩
    have hw0 : (w, (0 : Module.Dual R H)) ∈ 𝒢 k := (h𝒢 k _).mpr ⟨hw, zero_mem _⟩
    have h0 := hcl i j k (u, 0) (v, 0) (w, 0) hu0 hv0 hw0
    rw [hω_eval hu0 (bracket_mem_grading hv0 hw0), hω_eval hw0 (bracket_mem_grading hu0 hv0),
      hω_eval hv0 (bracket_mem_grading hw0 hu0), hbr hv0 hw0, hbr hu0 hv0, hbr hw0 hu0] at h0
    simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_zero, zero_add, zero_sub, smul_neg,
      smul_smul, koszulSign_add_right, koszulSign_comm k i, koszulSign_comm j i,
      koszulSign_comm k j, units_cancel_left] at h0
    have hneg := congrArg Neg.neg h0; simp only [neg_add, neg_neg, neg_zero] at hneg
    simp only [koszulSign_comm k j, koszulSign_comm j i]; rw [← hneg]; abel
  · intro hcyc i j k x y z hx hy hz
    have hx' := (h𝒢 i x).mp hx; have hy' := (h𝒢 j y).mp hy; have hz' := (h𝒢 k z).mp hz
    have htf' := (isTorsionFree_iff ℋ).mp htf.isTorsionFree
    have hterm : ∀ {p q r : ZMod 2} {a b c : H × Module.Dual R H},
        a ∈ 𝒢 p → b ∈ 𝒢 q → c ∈ 𝒢 r →
        koszulSign p r • ω a (bracket 𝒢 b c) = koszulSign p r • a.2 (bracket ℋ b.1 c.1) +
          (koszulSign p q * koszulSign q r) • c.2 (conn b.1 a.1) -
          koszulSign p q • b.2 (conn c.1 a.1) - koszulSign p q • α b.1 c.1 a.1 := by
      intro p q r a b c ha hb hc
      have ha' := (h𝒢 p a).mp ha; have hb' := (h𝒢 q b).mp hb; have hc' := (h𝒢 r c).mp hc
      rw [hω_eval ha (bracket_mem_grading hb hc), hbr hb hc]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, units_smul_linearMap_apply,
        hρ_eval a.1 hb'.1 hc'.2, hρ_eval a.1 hc'.1 hb'.2, smul_sub, smul_add, smul_neg,
        smul_smul, koszulSign_add_right, koszulSign_comm r q, koszulSign_mul_self, mul_one,
        units_cancel_left]
      rw [show koszulSign p r * (koszulSign p q * koszulSign p r * koszulSign q r) =
        koszulSign p q * koszulSign q r by rw [← mul_assoc, units_cancel_left]]; abel
    rw [hterm hx hy hz, hterm hz hx hy, hterm hy hz hx]
    have htf_eval : ∀ {p q : ZMod 2} {a b : H} (ξ : Module.Dual R H), a ∈ ℋ p → b ∈ ℋ q →
        ξ (bracket ℋ a b) = ξ (conn a b) - koszulSign p q • ξ (conn b a) := fun ξ ha hb ↦ by
      rw [← htf' _ _ _ _ ha hb, map_sub, map_units_smul]
    rw [htf_eval x.2 hy'.1 hz'.1, htf_eval y.2 hz'.1 hx'.1, htf_eval z.2 hx'.1 hy'.1]
    simp only [smul_sub, smul_smul, koszulSign_comm k i, koszulSign_comm j i, koszulSign_comm k j]
    have hα0 := hcyc i j k x.1 y.1 z.1 hx'.1 hy'.1 hz'.1
    simp only [koszulSign_comm k j, koszulSign_comm j i] at hα0
    rw [mul_comm (koszulSign i k) (koszulSign j k), mul_comm (koszulSign i j) (koszulSign i k),
      mul_comm (koszulSign i j) (koszulSign j k)]
    calc _ = -(koszulSign i k • α x.1 y.1 z.1 + koszulSign j k • α z.1 x.1 y.1 +
          koszulSign i j • α y.1 z.1 x.1) := by abel
      _ = 0 := by rw [hα0, neg_zero]

/-- For a torsion-free flat connection `conn` and a `2`-cocycle `α` for `dualConnRep ℋ conn`,
`tStarForm ℋ` is closed on `tStarLieSuperalgebra` iff `α` is cyclic. -/
theorem isClosedSuperForm_tStarForm_iff (conn : H →ₗ[R] H →ₗ[R] H)
    (α : H →ₗ[R] H →ₗ[R] Module.Dual R H) (htf : IsTorsionFreeFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (dualGrading ℋ) (dualConnRep ℋ conn) α) :
    let _ := tStarLieSuperalgebra ℋ conn α htf.isConnection htf.isFlat hcoc
    IsClosedSuperForm (tStarGrading ℋ) (tStarForm ℋ) ↔ IsCyclicTwoCocycle ℋ α :=
  isClosed_ext_iff ℋ (dualGrading ℋ) (tStarGrading ℋ) (fun _ _ ↦ mem_tStarGrading_iff)
    conn (dualConnRep ℋ conn) α (tStarForm ℋ) htf
    (isGradedLieSuperRep_dualConnRep ℋ htf.isConnection htf.isFlat)
    (fun v hu hξ ↦ dualConnRep_apply_of_mem ℋ conn v hu hξ) hcoc
    (fun hx hy ↦ tStarForm_apply_of_mem ℋ hx hy)

/-- For a torsion-free flat connection `conn` and a `2`-cocycle `β` for `piDualConnRep ℋ conn`,
`piTStarForm ℋ` is closed on `piTStarLieSuperalgebra` iff `β` is cyclic. -/
theorem isClosedSuperForm_piTStarForm_iff (conn : H →ₗ[R] H →ₗ[R] H)
    (β : H →ₗ[R] H →ₗ[R] Module.Dual R H) (htf : IsTorsionFreeFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (piDualGrading ℋ) (piDualConnRep ℋ conn) β) :
    let _ := piTStarLieSuperalgebra ℋ conn β htf.isConnection htf.isFlat hcoc
    IsClosedSuperForm (piTStarGrading ℋ) (piTStarForm ℋ) ↔ IsCyclicTwoCocycle ℋ β :=
  isClosed_ext_iff ℋ (piDualGrading ℋ) (piTStarGrading ℋ) (fun _ _ ↦ mem_piTStarGrading_iff)
    conn (piDualConnRep ℋ conn) β (piTStarForm ℋ) htf
    (isGradedLieSuperRep_piDualConnRep ℋ htf.isConnection htf.isFlat)
    (fun v hu hξ ↦ piDualConnRep_apply_of_mem ℋ conn v hu hξ) hcoc
    (fun hx hy ↦ piTStarForm_apply_of_mem ℋ hx hy)
end ClosednessAndForward

private lemma isCompl_range_inr_range_inl (R A B : Type*) [Semiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] :
    IsCompl (LinearMap.range (LinearMap.inr R A B)) (LinearMap.range (LinearMap.inl R A B)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; refine ⟨?_, ?_⟩
  · ext ⟨u, v⟩
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.inr_apply, LinearMap.inl_apply,
      Submodule.mem_bot, Prod.mk_eq_zero]
    exact ⟨fun ⟨⟨_, hb⟩, ⟨_, ha⟩⟩ ↦ ⟨(congrArg Prod.fst hb).symm, (congrArg Prod.snd ha).symm⟩,
      fun ⟨hu, hv⟩ ↦ by subst hu; subst hv; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩⟩
  · ext ⟨u, v⟩
    simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.inr_apply, LinearMap.inl_apply,
      Submodule.mem_top, iff_true]
    exact ⟨(0, v), ⟨v, rfl⟩, (u, 0), ⟨u, rfl⟩, by ext <;> simp⟩

private lemma forward_polarization_core {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    (ℋ : ZMod 2 → Submodule K H) [DirectSum.Decomposition ℋ] [LieSuperalgebra K ℋ]
    (𝒟 : ZMod 2 → Submodule K (Module.Dual K H)) [DirectSum.Decomposition 𝒟]
    (𝒢 : ZMod 2 → Submodule K (H × Module.Dual K H)) [DirectSum.Decomposition 𝒢]
    (h𝒢 : ∀ i (x : H × Module.Dual K H), x ∈ 𝒢 i ↔ x.1 ∈ ℋ i ∧ x.2 ∈ 𝒟 i)
    (hproj : ∀ i (x : H × Module.Dual K H), proj 𝒢 i x = (proj ℋ i x.1, proj 𝒟 i x.2))
    (ρ : H →ₗ[K] Module.End K (Module.Dual K H)) (α : H →ₗ[K] H →ₗ[K] Module.Dual K H)
    (ω : LinearMap.BilinForm K (H × Module.Dual K H))
    (hρ : IsGradedLieSuperRep ℋ 𝒟 ρ) (hcoc : IsSuperTwoCocycle ℋ 𝒟 ρ α)
    (hω_inl : ∀ u ξ v, ω (u, ξ) (v, 0) = ξ v) (hω_inr_zero : ∀ ξ ζ, ω (0, ξ) (0, ζ) = 0)
    (hω_inr_inj : ∀ u ξ, (∀ ζ, ω (u, ξ) (0, ζ) = 0) → u = 0) :
    let _ := mkExtLieSuperalgebra ℋ 𝒟 𝒢 h𝒢 ρ α hρ hcoc
    IsStrongPolarization 𝒢 ω (LinearMap.range (LinearMap.inr K H (Module.Dual K H)))
      (LinearMap.range (LinearMap.inl K H (Module.Dual K H))) := by
  dsimp only; let _ := mkExtLieSuperalgebra ℋ 𝒟 𝒢 h𝒢 ρ α hρ hcoc
  rw [isStrongPolarization_iff, isLagrangianIdeal_iff, isGradedIdeal_iff',
    isLagrangianSubmodule_iff, isLagrangianSubmodule_iff]
  refine ⟨⟨⟨fun i _ ⟨ξ, hξ⟩ ↦ by subst hξ; exact ⟨proj 𝒟 i ξ, by simp [hproj]⟩,
      fun x _ ⟨ξ, hξ⟩ ↦ by
        subst hξ; refine ⟨ρ x.1 ξ, Prod.ext (by change 0 = bracket ℋ x.1 0; simp) (by
          change ρ x.1 ξ = ρ x.1 ξ -
            (ρ 0 (proj 𝒟 0 x.2) + ρ (parityInvolution ℋ 0) (proj 𝒟 1 x.2)) + α x.1 0; simp)⟩⟩,
    ?_⟩, fun i _ ⟨u, hu⟩ ↦ by subst hu; exact ⟨proj ℋ i u, by simp [hproj]⟩, ?_,
    isCompl_range_inr_range_inl K H (Module.Dual K H)⟩
  · ext ⟨u, ξ⟩; simp only [mem_superOrtho_iff, LinearMap.mem_range, LinearMap.inr_apply]
    exact ⟨fun h ↦ ⟨ξ, Prod.ext (hω_inr_inj u ξ fun ζ ↦ h (0, ζ) ⟨ζ, rfl⟩).symm rfl⟩,
      fun ⟨ζ, hζ⟩ _ ⟨η, hη⟩ ↦ by cases hζ; cases hη; exact hω_inr_zero _ η⟩
  · ext ⟨u, ξ⟩; simp only [mem_superOrtho_iff, LinearMap.mem_range, LinearMap.inl_apply]
    exact ⟨fun h ↦ ⟨u, Prod.ext rfl (LinearMap.ext fun v ↦ by
        simpa only [hω_inl, LinearMap.zero_apply] using h (v, 0) ⟨v, rfl⟩).symm⟩,
      fun ⟨v, hv⟩ _ ⟨w, hw⟩ ↦ by cases hv; cases hw; simp [hω_inl]⟩

/-- Forward `T*`-extension theorem: given a torsion-free flat connection `conn` and a cyclic
`2`-cocycle `α` over a field `K`, the `T*`-extension is a strongly polarized orthosymplectic
quasi-Frobenius Lie superalgebra with polarization `({0} × H*, H × {0})`. -/
theorem tStar_isStronglyPolarizedOrthosymplectic {K H : Type*} [Field K] [AddCommGroup H]
    [Module K H] (ℋ : ZMod 2 → Submodule K H) [DirectSum.Decomposition ℋ] [LieSuperalgebra K ℋ]
    (conn : H →ₗ[K] H →ₗ[K] H) (α : H →ₗ[K] H →ₗ[K] Module.Dual K H)
    (htf : IsTorsionFreeFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (dualGrading ℋ) (dualConnRep ℋ conn) α)
    (hcyc : IsCyclicTwoCocycle ℋ α) :
    let _ := tStarLieSuperalgebra ℋ conn α htf.isConnection htf.isFlat hcoc
    IsOrthosymplecticQuasiFrobenius (tStarGrading ℋ) (tStarForm ℋ) ∧
      IsStrongPolarization (tStarGrading ℋ) (tStarForm ℋ)
        (LinearMap.range (LinearMap.inr K H (Module.Dual K H)))
        (LinearMap.range (LinearMap.inl K H (Module.Dual K H))) := by
  let _ := tStarLieSuperalgebra ℋ conn α htf.isConnection htf.isFlat hcoc
  refine ⟨(isOrthosymplecticQuasiFrobenius_iff _).mpr ⟨isOrthosymplecticForm_tStarForm ℋ,
      (isClosedSuperForm_tStarForm_iff ℋ conn α htf hcoc).mpr hcyc⟩,
    forward_polarization_core ℋ (dualGrading ℋ) (tStarGrading ℋ) (fun _ _ ↦ mem_tStarGrading_iff)
      (proj_tStarGrading_apply ℋ) (dualConnRep ℋ conn) α (tStarForm ℋ)
      (isGradedLieSuperRep_dualConnRep ℋ htf.isConnection htf.isFlat) hcoc
      (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp) fun u ξ h ↦ ?_⟩
  have hp : parityInvolution ℋ u = 0 := eq_zero_of_forall_dual_eq_zero fun ζ ↦ by
    simpa only [tStarForm_apply, map_zero, zero_sub, neg_eq_zero] using h ζ
  rw [← parityInvolution_involutive ℋ u, hp, map_zero]

/-- Forward `Π T*`-extension theorem: given a torsion-free flat connection `conn` and a cyclic
`2`-cocycle `β` over a field `K`, the `Π T*`-extension is a strongly polarized periplectic
quasi-Frobenius Lie superalgebra with polarization `({0} × Π(H*), H × {0})`. -/
theorem piTStar_isStronglyPolarizedPeriplectic {K H : Type*} [Field K] [AddCommGroup H]
    [Module K H] (ℋ : ZMod 2 → Submodule K H) [DirectSum.Decomposition ℋ] [LieSuperalgebra K ℋ]
    (conn : H →ₗ[K] H →ₗ[K] H) (β : H →ₗ[K] H →ₗ[K] Module.Dual K H)
    (htf : IsTorsionFreeFlat ℋ conn)
    (hcoc : IsSuperTwoCocycle ℋ (piDualGrading ℋ) (piDualConnRep ℋ conn) β)
    (hcyc : IsCyclicTwoCocycle ℋ β) :
    let _ := piTStarLieSuperalgebra ℋ conn β htf.isConnection htf.isFlat hcoc
    IsPeriplecticQuasiFrobenius (piTStarGrading ℋ) (piTStarForm ℋ) ∧
      IsStrongPolarization (piTStarGrading ℋ) (piTStarForm ℋ)
        (LinearMap.range (LinearMap.inr K H (Module.Dual K H)))
        (LinearMap.range (LinearMap.inl K H (Module.Dual K H))) := by
  let _ := piTStarLieSuperalgebra ℋ conn β htf.isConnection htf.isFlat hcoc
  exact ⟨(isPeriplecticQuasiFrobenius_iff _).mpr ⟨isPeriplecticForm_piTStarForm ℋ,
      (isClosedSuperForm_piTStarForm_iff ℋ conn β htf hcoc).mpr hcyc⟩,
    forward_polarization_core ℋ (piDualGrading ℋ) (piTStarGrading ℋ)
      (fun _ _ ↦ mem_piTStarGrading_iff) (proj_piTStarGrading_apply ℋ) (piDualConnRep ℋ conn) β
      (piTStarForm ℋ) (isGradedLieSuperRep_piDualConnRep ℋ htf.isConnection htf.isFlat) hcoc
      (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp) fun u ξ h ↦
        eq_zero_of_forall_dual_eq_zero fun ζ ↦ by
          simpa only [piTStarForm_apply, map_zero, zero_sub, neg_eq_zero] using h ζ⟩

/-! ### Isomorphisms of strongly polarized quasi-Frobenius Lie superalgebras -/

section IsoDefs
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
variable [AddCommGroup L₂] [Module R L₂]
variable (ℒ₁ : ZMod 2 → Submodule R L₁) [DirectSum.Decomposition ℒ₁] [LieSuperalgebra R ℒ₁]
variable (ℒ₂ : ZMod 2 → Submodule R L₂) [DirectSum.Decomposition ℒ₂] [LieSuperalgebra R ℒ₂]

/-- A grading-preserving linear equivalence `e : L₁ ≃ₗ[R] L₂` is an isomorphism of Lie
superalgebras if it preserves both the grading and the superbracket. -/
def IsGradedLieSuperIso (e : L₁ ≃ₗ[R] L₂) : Prop :=
  (∀ (i : ZMod 2) (x : L₁), x ∈ ℒ₁ i ↔ e x ∈ ℒ₂ i) ∧
    (∀ x y : L₁, e (bracket ℒ₁ x y) = bracket ℒ₂ (e x) (e y))
theorem isGradedLieSuperIso_def (e : L₁ ≃ₗ[R] L₂) :
    IsGradedLieSuperIso ℒ₁ ℒ₂ e = ((∀ (i : ZMod 2) (x : L₁), x ∈ ℒ₁ i ↔ e x ∈ ℒ₂ i) ∧
      (∀ x y : L₁, e (bracket ℒ₁ x y) = bracket ℒ₂ (e x) (e y))) := by rfl
@[simp, grind =] theorem isGradedLieSuperIso_iff {e : L₁ ≃ₗ[R] L₂} :
    IsGradedLieSuperIso ℒ₁ ℒ₂ e ↔ (∀ (i : ZMod 2) (x : L₁), x ∈ ℒ₁ i ↔ e x ∈ ℒ₂ i) ∧
      (∀ x y : L₁, e (bracket ℒ₁ x y) = bracket ℒ₂ (e x) (e y)) := by rfl

/-- An isomorphism of strongly polarized quasi-Frobenius Lie superalgebras preserves the graded Lie
superalgebra structure, pulls back the bilinear form, and maps the strong polarization `(A₁, N₁)`
onto `(A₂, N₂)`. -/
def IsStronglyPolarizedQFIso (ω₁ : LinearMap.BilinForm R L₁) (ω₂ : LinearMap.BilinForm R L₂)
    (A₁ N₁ : Submodule R L₁) (A₂ N₂ : Submodule R L₂) (e : L₁ ≃ₗ[R] L₂) : Prop :=
  IsGradedLieSuperIso ℒ₁ ℒ₂ e ∧ (∀ x y : L₁, ω₂ (e x) (e y) = ω₁ x y) ∧
    Submodule.map e.toLinearMap A₁ = A₂ ∧ Submodule.map e.toLinearMap N₁ = N₂
theorem isStronglyPolarizedQFIso_def (ω₁ : LinearMap.BilinForm R L₁)
    (ω₂ : LinearMap.BilinForm R L₂) (A₁ N₁ : Submodule R L₁) (A₂ N₂ : Submodule R L₂)
    (e : L₁ ≃ₗ[R] L₂) :
    IsStronglyPolarizedQFIso ℒ₁ ℒ₂ ω₁ ω₂ A₁ N₁ A₂ N₂ e =
      (IsGradedLieSuperIso ℒ₁ ℒ₂ e ∧ (∀ x y : L₁, ω₂ (e x) (e y) = ω₁ x y) ∧
        Submodule.map e.toLinearMap A₁ = A₂ ∧ Submodule.map e.toLinearMap N₁ = N₂) := by rfl
@[simp, grind =] theorem isStronglyPolarizedQFIso_iff {ω₁ : LinearMap.BilinForm R L₁}
    {ω₂ : LinearMap.BilinForm R L₂} {A₁ N₁ : Submodule R L₁} {A₂ N₂ : Submodule R L₂}
    {e : L₁ ≃ₗ[R] L₂} :
    IsStronglyPolarizedQFIso ℒ₁ ℒ₂ ω₁ ω₂ A₁ N₁ A₂ N₂ e ↔
      IsGradedLieSuperIso ℒ₁ ℒ₂ e ∧ (∀ x y : L₁, ω₂ (e x) (e y) = ω₁ x y) ∧
        Submodule.map e.toLinearMap A₁ = A₂ ∧ Submodule.map e.toLinearMap N₁ = N₂ := by rfl
end IsoDefs

/-! ### Quotient Lie superalgebra, quotient connection, and converse theorem -/

section QuotientLieSuperalgebra
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The induced `ZMod 2`-grading `i ↦ Submodule.map A.mkQ (ℒ i)` on `L ⧸ A`. -/
def quotGrading (ℒ : ZMod 2 → Submodule R L) (A : Submodule R L) (i : ZMod 2) :
    Submodule R (L ⧸ A) := Submodule.map A.mkQ (ℒ i)
theorem quotGrading_def (ℒ : ZMod 2 → Submodule R L) (A : Submodule R L) (i : ZMod 2) :
    quotGrading ℒ A i = Submodule.map A.mkQ (ℒ i) := by rfl
@[simp, grind =] theorem mem_quotGrading_iff {ℒ : ZMod 2 → Submodule R L} {A : Submodule R L}
    {i : ZMod 2} {u : L ⧸ A} : u ∈ quotGrading ℒ A i ↔ ∃ x ∈ ℒ i, A.mkQ x = u := by rfl

/-- Every quotient by a graded submodule `A` inherits a canonical `DirectSum.Decomposition` along
`quotGrading ℒ A`. -/
@[instance_reducible] def decompositionQuotGrading (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] {A : Submodule R L} (hA : IsGradedSubmodule ℒ A) :
    DirectSum.Decomposition (quotGrading ℒ A) :=
  let qproj (i : ZMod 2) : (L ⧸ A) →ₗ[R] ↥(quotGrading ℒ A i) :=
    A.liftQ ((A.mkQ.comp (proj ℒ i)).codRestrict (quotGrading ℒ A i) fun x ↦
        mem_quotGrading_iff.mpr ⟨proj ℒ i x, proj_mem ℒ i x, rfl⟩)
      fun a ha ↦ LinearMap.mem_ker.mpr <| Subtype.ext (mkQ_eq_zero_of_mem (hA i a ha))
  have hqproj : ∀ i x, ((qproj i (A.mkQ x) : ↥(quotGrading ℒ A i)) : L ⧸ A) = A.mkQ (proj ℒ i x) :=
    fun _ _ ↦ rfl
  DirectSum.Decomposition.ofLinearMap (quotGrading ℒ A)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℒ A i)) 0).comp (qproj 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(quotGrading ℒ A i)) 1).comp (qproj 1))
    (A.linearMap_qext <| LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, hqproj]; rw [← map_add, proj_zero_add_proj_one ℒ x])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun ⟨u, hu⟩ ↦ by
      rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [show qproj 0 (A.mkQ x) = ⟨A.mkQ x, hu⟩ from Subtype.ext (by
            rw [hqproj, proj_of_mem_same ℒ hx]), show qproj 1 (A.mkQ x) = 0 from Subtype.ext (by
            rw [hqproj, proj_of_mem_ne ℒ hx zmod2_zero_ne_one, map_zero, Submodule.coe_zero]),
          map_zero, add_zero]
      · rw [show qproj 0 (A.mkQ x) = 0 from Subtype.ext (by
            rw [hqproj, proj_of_mem_ne ℒ hx zmod2_one_ne_zero, map_zero, Submodule.coe_zero]),
          show qproj 1 (A.mkQ x) = ⟨A.mkQ x, hu⟩ from Subtype.ext (by
            rw [hqproj, proj_of_mem_same ℒ hx]), map_zero, zero_add])

/-- The homogeneous projection on `quotGrading ℒ A` commutes with the quotient map `A.mkQ`. -/
@[grind =] theorem proj_quotGrading_mkQ (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] {A : Submodule R L} [DirectSum.Decomposition (quotGrading ℒ A)]
    (i : ZMod 2) (x : L) : proj (quotGrading ℒ A) i (A.mkQ x) = A.mkQ (proj ℒ i x) := by
  have h0 : A.mkQ (proj ℒ 0 x) ∈ quotGrading ℒ A 0 := mem_quotGrading_iff.mpr ⟨_, proj_mem .., rfl⟩
  have h1 : A.mkQ (proj ℒ 1 x) ∈ quotGrading ℒ A 1 := mem_quotGrading_iff.mpr ⟨_, proj_mem .., rfl⟩
  conv_lhs => rw [show A.mkQ x = A.mkQ (proj ℒ 0 x) + A.mkQ (proj ℒ 1 x) from by
    rw [← map_add, proj_zero_add_proj_one ℒ x], map_add]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same (quotGrading ℒ A) h0,
      proj_of_mem_ne (quotGrading ℒ A) h1 zmod2_one_ne_zero, add_zero]
  · rw [proj_of_mem_ne (quotGrading ℒ A) h0 zmod2_zero_ne_one,
      proj_of_mem_same (quotGrading ℒ A) h1, zero_add]

/-- The quotient Lie superalgebra `(L ⧸ A, quotGrading ℒ A)` modulo a graded ideal `A`. -/
@[instance_reducible] def quotLieSuperalgebra (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {A : Submodule R L}
    (hA : IsGradedIdeal' ℒ A) :
    let _ := decompositionQuotGrading ℒ hA.isGradedSubmodule
    LieSuperalgebra R (quotGrading ℒ A) :=
  let _ := decompositionQuotGrading ℒ hA.isGradedSubmodule
  let br : (L ⧸ A) →ₗ[R] (L ⧸ A) →ₗ[R] (L ⧸ A) := A.liftQ
    { toFun := fun x ↦ A.liftQ (A.mkQ.comp (bracket ℒ x)) fun _ hb ↦
        LinearMap.mem_ker.mpr (mkQ_eq_zero_of_mem (hA.bracket_mem_of_mem_right x hb))
      map_add' := fun x₁ x₂ ↦ A.linearMap_qext <| LinearMap.ext fun y ↦ by
        change A.mkQ (bracket ℒ (x₁ + x₂) y) = A.mkQ (bracket ℒ x₁ y) + A.mkQ (bracket ℒ x₂ y); simp
      map_smul' := fun r x ↦ A.linearMap_qext <| LinearMap.ext fun y ↦ by
        change A.mkQ (bracket ℒ (r • x) y) = r • A.mkQ (bracket ℒ x y); simp }
    fun a ha ↦ LinearMap.mem_ker.mpr <| A.linearMap_qext <| LinearMap.ext fun y ↦
      mkQ_eq_zero_of_mem (hA.bracket_mem_of_mem_left ha y)
  { bracket := br
    bracket_mem_grading := fun {i j u v} hu hv ↦ by
      rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
      rcases mem_quotGrading_iff.mp hv with ⟨y, hy, rfl⟩
      exact mem_quotGrading_iff.mpr ⟨bracket ℒ x y, bracket_mem_grading hx hy, rfl⟩
    bracket_skew := fun {i j u v} hu hv ↦ by
      rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
      rcases mem_quotGrading_iff.mp hv with ⟨y, hy, rfl⟩
      change A.mkQ (bracket ℒ x y) = -(koszulSign i j • A.mkQ (bracket ℒ y x))
      rw [← map_units_smul, ← map_neg, bracket_skew hx hy]
    bracket_jacobi := fun {i j u v} w hu hv ↦ by
      rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
      rcases mem_quotGrading_iff.mp hv with ⟨y, hy, rfl⟩
      rcases A.mkQ_surjective w with ⟨z, rfl⟩
      change A.mkQ (bracket ℒ x (bracket ℒ y z)) =
        A.mkQ (bracket ℒ (bracket ℒ x y) z) + koszulSign i j • A.mkQ (bracket ℒ y (bracket ℒ x z))
      rw [← map_units_smul, ← map_add, bracket_jacobi z hx hy] }

theorem quotLieSuperalgebra_bracket_mkQ (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {A : Submodule R L}
    (hA : IsGradedIdeal' ℒ A) (x y : L) :
    (quotLieSuperalgebra ℒ hA).bracket (A.mkQ x) (A.mkQ y) = A.mkQ (bracket ℒ x y) := by rfl
end QuotientLieSuperalgebra

section QuotientConnectionAndConverse
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]

private noncomputable def polarSection {A N : Submodule K L} (hCompl : IsCompl A N) :
    (L ⧸ A) ≃ₗ[K] ↥N :=
  (LinearEquiv.ofBijective (A.mkQ.comp N.subtype) ⟨(injective_iff_map_eq_zero _).mpr fun n hn ↦ by
    have hbot : n.val ∈ A ⊓ N := ⟨(Submodule.Quotient.mk_eq_zero A).mp hn, n.property⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hbot; exact Subtype.ext hbot, fun u ↦ by
    rcases A.mkQ_surjective u with ⟨x, rfl⟩
    rcases Submodule.mem_sup.mp (show x ∈ A ⊔ N by rw [hCompl.sup_eq_top]; trivial) with
      ⟨a, ha, n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, by
      change A.mkQ n = A.mkQ (a + n); rw [map_add, mkQ_eq_zero_of_mem ha, zero_add]⟩⟩).symm
private lemma polarSection_mkQ {A N : Submodule K L} (hCompl : IsCompl A N) (u : L ⧸ A) :
    A.mkQ (polarSection hCompl u : L) = u := LinearEquiv.symm_apply_apply (polarSection hCompl) u
private noncomputable def polarProjA {A N : Submodule K L} (hCompl : IsCompl A N) : L →ₗ[K] ↥A :=
  LinearMap.linearProjOfIsCompl N A.subtype A.injective_subtype
    (by simpa [Submodule.range_subtype] using hCompl)
private lemma polarProjA_apply_A {A N : Submodule K L} (hCompl : IsCompl A N) (a : ↥A) :
    polarProjA hCompl a.val = a :=
  LinearMap.linearProjOfIsCompl_apply_left N A.subtype A.injective_subtype _ a
private lemma polarProjA_apply_N {A N : Submodule K L} (hCompl : IsCompl A N) {n : L} (hn : n ∈ N) :
    polarProjA hCompl n = 0 :=
  LinearMap.linearProjOfIsCompl_apply_right' N A.subtype A.injective_subtype _ n hn
private lemma polarProjA_add_section {A N : Submodule K L} (hCompl : IsCompl A N) (x : L) :
    (polarProjA hCompl x : L) + (polarSection hCompl (A.mkQ x) : L) = x := by
  rcases Submodule.mem_sup.mp (show x ∈ A ⊔ N by rw [hCompl.sup_eq_top]; trivial) with
    ⟨a, ha, n, hn, rfl⟩
  rw [show polarProjA hCompl (a + n) = ⟨a, ha⟩ by
        rw [map_add, polarProjA_apply_A hCompl ⟨a, ha⟩, polarProjA_apply_N hCompl hn, add_zero],
    show polarSection hCompl (A.mkQ (a + n)) = ⟨n, hn⟩ by
        apply (polarSection hCompl).symm.injective; rw [LinearEquiv.symm_apply_apply]
        change A.mkQ (a + n) = A.mkQ n; rw [map_add, mkQ_eq_zero_of_mem ha, zero_add]]
private lemma polarProjA_mem {A N : Submodule K L} (hCompl : IsCompl A N)
    (hAgr : IsGradedSubmodule ℒ A) (hNgr : IsGradedSubmodule ℒ N)
    {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) : (polarProjA hCompl x : L) ∈ ℒ i := by
  have hsum : proj ℒ (i + 1) (polarProjA hCompl x : L) +
      proj ℒ (i + 1) (polarSection hCompl (A.mkQ x) : L) = 0 := by
    rw [← map_add, polarProjA_add_section hCompl x,
      proj_of_mem_ne ℒ hx (zmod2_add_one_ne_self i).symm]
  have hdisj : proj ℒ (i + 1) (polarProjA hCompl x : L) ∈ A ⊓ N :=
    ⟨hAgr (i + 1) _ (polarProjA hCompl x).property, eq_neg_of_add_eq_zero_left hsum ▸
      N.neg_mem (hNgr (i + 1) _ (polarSection hCompl (A.mkQ x)).property)⟩
  rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hdisj
  rw [show (polarProjA hCompl x : L) = proj ℒ i (polarProjA hCompl x : L) from by
    simpa only [hdisj, add_zero] using (proj_add_proj_add_one ℒ i (polarProjA hCompl x : L)).symm]
  exact proj_mem ℒ i _
private lemma polarSection_mem {A N : Submodule K L} (hCompl : IsCompl A N)
    (hAgr : IsGradedSubmodule ℒ A) (hNgr : IsGradedSubmodule ℒ N)
    {i : ZMod 2} {u : L ⧸ A} (hu : u ∈ quotGrading ℒ A i) : (polarSection hCompl u : L) ∈ ℒ i := by
  rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
  rw [eq_sub_of_add_eq' (polarProjA_add_section hCompl x)]
  exact sub_mem hx (polarProjA_mem ℒ hCompl hAgr hNgr hx)

variable [LieSuperalgebra K ℒ]

/-- The induced pairing `(L ⧸ A) × A → K` from a bilinear form `ω` and a Lagrangian submodule `A`,
given by `quotPairing ω hA (A.mkQ x) a = ω x a.1`. -/
def quotPairing (ω : LinearMap.BilinForm K L) {A : Submodule K L}
    (hA : IsLagrangianSubmodule ω A) : (L ⧸ A) →ₗ[K] Module.Dual K ↥A :=
  A.liftQ (A.subtype.dualMap.comp ω) fun a ha ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun b ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.coe_subtype,
      LinearMap.zero_apply] using hA.apply_eq_zero ha b.property

@[grind =] theorem quotPairing_mkQ (ω : LinearMap.BilinForm K L) {A : Submodule K L}
    (hA : IsLagrangianSubmodule ω A) (x : L) (a : ↥A) :
    quotPairing ω hA (A.mkQ x) a = ω x a.val := by rfl

private lemma quotPairing_injective {ω : LinearMap.BilinForm K L} {A : Submodule K L}
    (hA : IsLagrangianSubmodule ω A) : Function.Injective (quotPairing ω hA) := by
  rw [injective_iff_map_eq_zero]; intro u hu; rcases A.mkQ_surjective u with ⟨x, rfl⟩
  have hx : x ∈ superOrtho ω A := mem_superOrtho_iff.mpr fun a ha ↦ by
    simpa only [quotPairing_mkQ, LinearMap.zero_apply] using
      congrArg (fun φ : Module.Dual K ↥A ↦ φ ⟨a, ha⟩) hu
  rw [isLagrangianSubmodule_iff.mp hA] at hx; exact mkQ_eq_zero_of_mem hx

private def quotConnRaw (ω : LinearMap.BilinForm K L) {A : Submodule K L} (x y : L) :
    Module.Dual K ↥A where
  toFun a := -(ω y (bracket ℒ (proj ℒ 0 x) a.val) +
    ω (parityInvolution ℒ y) (bracket ℒ (proj ℒ 1 x) a.val))
  map_add' _ _ := by simp only [Submodule.coe_add, map_add]; abel
  map_smul' _ _ := by simp only [SetLike.val_smul, map_smul, smul_add, smul_neg, RingHom.id_apply]
private def quotConnRight {ω : LinearMap.BilinForm K L} {A : Submodule K L}
    (hA : IsLagrangianIdeal ℒ ω A) (x : L) : (L ⧸ A) →ₗ[K] Module.Dual K ↥A :=
  A.liftQ
    { toFun := quotConnRaw ℒ ω x
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.add_apply, quotConnRaw, LinearMap.coe_mk, AddHom.coe_mk, map_add]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.smul_apply, quotConnRaw, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          smul_add, smul_neg, RingHom.id_apply] }
    fun b hb ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun a ↦ by
      have hid := hA.isGradedIdeal; have hlag := hA.isLagrangianSubmodule
      have hb' : parityInvolution ℒ b ∈ A := parityInvolution_apply ℒ b ▸
        sub_mem (hid.isGradedSubmodule 0 b hb) (hid.isGradedSubmodule 1 b hb)
      change -(ω b (bracket ℒ (proj ℒ 0 x) a.val) +
        ω (parityInvolution ℒ b) (bracket ℒ (proj ℒ 1 x) a.val)) = 0
      rw [hlag.apply_eq_zero hb (hid.bracket_mem_of_mem_right _ a.property),
        hlag.apply_eq_zero hb' (hid.bracket_mem_of_mem_right _ a.property), add_zero, neg_zero]
private lemma quotConnRight_mkQ {ω : LinearMap.BilinForm K L} {A : Submodule K L}
    (hA : IsLagrangianIdeal ℒ ω A) (x y : L) (a : ↥A) : quotConnRight ℒ hA x (A.mkQ y) a =
      -(ω y (bracket ℒ (proj ℒ 0 x) a.val) +
        ω (parityInvolution ℒ y) (bracket ℒ (proj ℒ 1 x) a.val)) :=
  rfl
private def quotConnFunctional {ω : LinearMap.BilinForm K L} (hQF : IsQuasiFrobenius ℒ ω)
    {A : Submodule K L} (hA : IsLagrangianIdeal ℒ ω A) :
    (L ⧸ A) →ₗ[K] (L ⧸ A) →ₗ[K] Module.Dual K ↥A :=
  have hab := hA.isAbelian hQF
  A.liftQ
    { toFun := quotConnRight ℒ hA
      map_add' := fun _ _ ↦ A.linearMap_qext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, quotConnRight_mkQ, map_add]; abel
      map_smul' := fun _ _ ↦ A.linearMap_qext <| LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, quotConnRight_mkQ, map_smul,
          smul_add, smul_neg, RingHom.id_apply] }
    fun b hb ↦ LinearMap.mem_ker.mpr <| A.linearMap_qext <| LinearMap.ext fun _ ↦ LinearMap.ext
      fun a ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
          quotConnRight_mkQ, hab _ (hA.isGradedIdeal.isGradedSubmodule 0 b hb) _ a.property,
          hab _ (hA.isGradedIdeal.isGradedSubmodule 1 b hb) _ a.property, map_zero, add_zero,
          neg_zero]

variable [FiniteDimensional K L]

private noncomputable def quotPairingEquiv {ω : LinearMap.BilinForm K L}
    (hω : ω.Nondegenerate) {A : Submodule K L} (hA : IsLagrangianSubmodule ω A) :
    (L ⧸ A) ≃ₗ[K] Module.Dual K ↥A := by
  have hfin : Module.finrank K (L ⧸ A) = Module.finrank K (Module.Dual K ↥A) := by
    have hq := Submodule.finrank_quotient_add_finrank A
    have hl := two_mul_finrank_of_isLagrangianSubmodule hω hA
    rw [Subspace.dual_finrank_eq]; omega
  exact LinearEquiv.ofBijective (quotPairing ω hA) ⟨quotPairing_injective hA,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp (quotPairing_injective hA)⟩

/-- The quotient connection `∇` on `L ⧸ A` associated with a Lagrangian ideal `A` of a
finite-dimensional quasi-Frobenius Lie superalgebra `(L, ℒ, ω)`, characterized by
`quotPairing ω hA (quotConnection ℒ ω hQF hA (A.mkQ x) (A.mkQ y)) a =
  -(koszulSign i j • ω y [x, a])` for `x ∈ ℒ i`, `y ∈ ℒ j`, `a ∈ A`. -/
noncomputable def quotConnection (ω : LinearMap.BilinForm K L) (hQF : IsQuasiFrobenius ℒ ω)
    {A : Submodule K L} (hA : IsLagrangianIdeal ℒ ω A) :
    (L ⧸ A) →ₗ[K] (L ⧸ A) →ₗ[K] (L ⧸ A) :=
  LinearMap.mk₂ K (fun u v ↦ (quotPairingEquiv hQF.nondegenerate hA.isLagrangianSubmodule).symm
      (quotConnFunctional ℒ hQF hA u v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Defining identity of `quotConnection` on homogeneous representatives `x ∈ ℒ i`, `y ∈ ℒ j`. -/
theorem quotPairing_quotConnection_mkQ (ω : LinearMap.BilinForm K L) (hQF : IsQuasiFrobenius ℒ ω)
    {A : Submodule K L} (hA : IsLagrangianIdeal ℒ ω A) {i j : ZMod 2} {x y : L} (a : ↥A)
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    quotPairing ω hA.isLagrangianSubmodule (quotConnection ℒ ω hQF hA (A.mkQ x) (A.mkQ y)) a =
      -(koszulSign i j • ω y (bracket ℒ x a.val)) := by
  change (quotPairingEquiv hQF.nondegenerate hA.isLagrangianSubmodule)
    ((quotPairingEquiv hQF.nondegenerate hA.isLagrangianSubmodule).symm
      (quotConnFunctional ℒ hQF hA (A.mkQ x) (A.mkQ y))) a = _
  rw [LinearEquiv.apply_symm_apply]
  change -(ω y (bracket ℒ (proj ℒ 0 x) a.val) +
    ω (parityInvolution ℒ y) (bracket ℒ (proj ℒ 1 x) a.val)) = _
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_zero_ne_one]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_one_ne_zero,
      parityInvolution_of_mem_zero ℒ hy]
  · simp [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx zmod2_one_ne_zero,
      parityInvolution_of_mem_one ℒ hy]

/-- For any finite-dimensional homogeneous quasi-Frobenius Lie superalgebra `(L, ℒ, ω)` with a
Lagrangian ideal `A`, `quotConnection` is a torsion-free flat connection on
`(L ⧸ A, quotGrading ℒ A)`. -/
theorem isTorsionFreeFlat_quotConnection {γ : ZMod 2} {ω : LinearMap.BilinForm K L}
    (hQF : IsQuasiFrobenius ℒ ω) (hhom : IsHomogeneousBilinForm ℒ γ ω)
    {A : Submodule K L} (hA : IsLagrangianIdeal ℒ ω A) :
    let _ := decompositionQuotGrading ℒ hA.isGradedIdeal.isGradedSubmodule
    let _ := quotLieSuperalgebra ℒ hA.isGradedIdeal
    IsTorsionFreeFlat (quotGrading ℒ A) (quotConnection ℒ ω hQF hA) := by
  dsimp only
  let _ := decompositionQuotGrading ℒ hA.isGradedIdeal.isGradedSubmodule
  let _ := quotLieSuperalgebra ℒ hA.isGradedIdeal
  have hqinj := quotPairing_injective hA.isLagrangianSubmodule
  let conn := quotConnection ℒ ω hQF hA
  have hqp : ∀ {i j : ZMod 2} {x y : L} (a : ↥A), x ∈ ℒ i → y ∈ ℒ j →
      quotPairing ω hA.isLagrangianSubmodule (conn (A.mkQ x) (A.mkQ y)) a =
        -(koszulSign i j • ω y (bracket ℒ x a.val)) :=
    fun a hx hy ↦ quotPairing_quotConnection_mkQ ℒ ω hQF hA a hx hy
  have hsplitA : ∀ a : ↥A,
      a = ⟨proj ℒ 0 a.val, hA.isGradedIdeal.isGradedSubmodule 0 a.val a.property⟩ +
        ⟨proj ℒ 1 a.val, hA.isGradedIdeal.isGradedSubmodule 1 a.val a.property⟩ :=
    fun a ↦ Subtype.ext (proj_zero_add_proj_one ℒ a.val).symm
  have hconn : IsConnection (quotGrading ℒ A) conn := by
    rw [isConnection_iff]; intro i j u v hu hv
    rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
    rcases mem_quotGrading_iff.mp hv with ⟨y, hy, rfl⟩
    have hproj : proj (quotGrading ℒ A) (i + j + 1) (conn (A.mkQ x) (A.mkQ y)) = 0 := by
      apply hqinj; rw [map_zero]; ext a
      have ha : ∀ {k : ZMod 2} {b : ↥A}, b.val ∈ ℒ k → quotPairing ω hA.isLagrangianSubmodule
            (proj (quotGrading ℒ A) (i + j + 1) (conn (A.mkQ x) (A.mkQ y))) b = 0 := by
        intro k b hb
        rcases mem_quotGrading_iff.mp (proj_mem (quotGrading ℒ A) (i + j + 1) _) with ⟨w1, hw1, h1⟩
        rcases mem_quotGrading_iff.mp (proj_mem (quotGrading ℒ A) (i + j) _) with ⟨w0, hw0, h0⟩
        by_cases hpar : (i + j + 1) + k = γ
        · have hne : (i + j) + k ≠ γ := fun h ↦ zmod2_add_one_ne_self ((i + j) + k) (by
            rw [← hpar] at h; calc (i + j) + k + 1 = (i + j + 1) + k := by abel
              _ = (i + j) + k := h.symm)
          have hsum : quotPairing ω hA.isLagrangianSubmodule
                (proj (quotGrading ℒ A) (i + j) (conn (A.mkQ x) (A.mkQ y))) b +
              quotPairing ω hA.isLagrangianSubmodule
                (proj (quotGrading ℒ A) (i + j + 1) (conn (A.mkQ x) (A.mkQ y))) b =
              quotPairing ω hA.isLagrangianSubmodule (conn (A.mkQ x) (A.mkQ y)) b := by
            rw [← LinearMap.add_apply, ← map_add, proj_add_proj_add_one (quotGrading ℒ A) (i + j)]
          rw [← h0, quotPairing_mkQ, hhom.apply_eq_zero hw0 hb hne, zero_add] at hsum
          rw [hsum, hqp b hx hy, hhom.apply_eq_zero hy (bracket_mem_grading hx hb) (by
            simpa only [show j + (i + k) = (i + j) + k by abel] using hne), smul_zero, neg_zero]
        · rw [← h1, quotPairing_mkQ, hhom.apply_eq_zero hw1 hb hpar]
      rw [hsplitA a, map_add, ha (proj_mem ℒ 0 a.val), ha (proj_mem ℒ 1 a.val), add_zero]; rfl
    rw [show conn (A.mkQ x) (A.mkQ y) = proj (quotGrading ℒ A) (i + j) _ from by
      simpa only [hproj, add_zero] using
        (proj_add_proj_add_one (quotGrading ℒ A) (i + j) (conn (A.mkQ x) (A.mkQ y))).symm]
    exact proj_mem (quotGrading ℒ A) (i + j) _
  rw [isTorsionFreeFlat_iff]; refine ⟨hconn, ?_, ?_⟩
  · rw [isTorsionFree_iff]; intro i j u v hu hv
    rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
    rcases mem_quotGrading_iff.mp hv with ⟨y, hy, rfl⟩
    have hcl := (isClosedSuperForm_iff_bracket_left hQF.isSuperSkew).mp hQF.isClosed
    apply hqinj; ext a
    have ha : ∀ {k : ZMod 2} {b : ↥A}, b.val ∈ ℒ k → quotPairing ω hA.isLagrangianSubmodule
          (conn (A.mkQ x) (A.mkQ y) - koszulSign i j • conn (A.mkQ y) (A.mkQ x)) b =
          quotPairing ω hA.isLagrangianSubmodule
            (bracket (quotGrading ℒ A) (A.mkQ x) (A.mkQ y)) b := fun hb ↦ by
      rw [map_sub, LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply, hqp _ hx hy,
        hqp _ hy hx, quotLieSuperalgebra_bracket_mkQ, quotPairing_mkQ, hcl hx hy hb, smul_neg,
        smul_smul, koszulSign_comm j i, koszulSign_mul_self, one_smul]; abel
    rw [hsplitA a, map_add, map_add, ha (proj_mem ℒ 0 a.val), ha (proj_mem ℒ 1 a.val)]
  · rw [isFlat_iff]; intro i j u v w hu hv
    rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩
    rcases mem_quotGrading_iff.mp hv with ⟨y, hy, rfl⟩
    have hhom_w : ∀ {k : ZMod 2} {q : L ⧸ A}, q ∈ quotGrading ℒ A k →
        conn (A.mkQ x) (conn (A.mkQ y) q) - koszulSign i j • conn (A.mkQ y) (conn (A.mkQ x) q) =
          conn (bracket (quotGrading ℒ A) (A.mkQ x) (A.mkQ y)) q := by
      intro k q hq
      rcases mem_quotGrading_iff.mp hq with ⟨z, hz, rfl⟩
      rcases mem_quotGrading_iff.mp (hconn.apply_mem hv hq) with ⟨yz, hyz, hmk_yz⟩
      rcases mem_quotGrading_iff.mp (hconn.apply_mem hu hq) with ⟨xz, hxz, hmk_xz⟩
      apply hqinj; ext a
      rw [map_sub, LinearMap.sub_apply, map_units_smul, units_smul_linearMap_apply,
        ← hmk_yz, ← hmk_xz, quotLieSuperalgebra_bracket_mkQ, hqp a hx hyz, hqp a hy hxz,
        hqp a (bracket_mem_grading hx hy) hz,
        show ω yz (bracket ℒ x a.val) = quotPairing ω hA.isLagrangianSubmodule
            (conn (A.mkQ y) (A.mkQ z))
            ⟨_, hA.isGradedIdeal.bracket_mem_of_mem_right x a.property⟩ from
          by rw [← hmk_yz, quotPairing_mkQ],
        show ω xz (bracket ℒ y a.val) = quotPairing ω hA.isLagrangianSubmodule
            (conn (A.mkQ x) (A.mkQ z))
            ⟨_, hA.isGradedIdeal.bracket_mem_of_mem_right y a.property⟩ from
          by rw [← hmk_xz, quotPairing_mkQ], hqp _ hy hz, hqp _ hx hz]
      simp only [smul_neg, neg_neg, smul_smul, koszulSign_add_left, koszulSign_add_right]
      rw [show koszulSign i j * koszulSign i k * koszulSign j k =
            koszulSign i k * koszulSign j k * koszulSign i j by ac_rfl,
        show koszulSign i j * (koszulSign j i * koszulSign j k * koszulSign i k) =
            koszulSign i k * koszulSign j k by rw [← mul_assoc, ks_adj_cancel, mul_comm]]
      have hj := congrArg (fun b : L ↦ (koszulSign i k * koszulSign j k) • ω z b)
        (bracket_jacobi (ℒ := ℒ) a.val hx hy)
      simp only [map_add, map_units_smul, smul_add, smul_smul] at hj
      exact sub_eq_zero.mp (by rw [sub_neg_eq_add, hj]; abel)
    change conn (A.mkQ x) (conn (A.mkQ y) w) - koszulSign i j • conn (A.mkQ y) (conn (A.mkQ x) w) =
      conn (bracket (quotGrading ℒ A) (A.mkQ x) (A.mkQ y)) w
    rw [← proj_zero_add_proj_one (quotGrading ℒ A) w]
    simp only [map_add, smul_add, ← sub_add_sub_comm, hhom_w (proj_mem (quotGrading ℒ A) 0 w),
      hhom_w (proj_mem (quotGrading ℒ A) 1 w)]

private noncomputable def dualIsoOfLagrangian {ω : LinearMap.BilinForm K L}
    (hω : ω.Nondegenerate) {A : Submodule K L} (hA : IsLagrangianSubmodule ω A) :
    ↥A ≃ₗ[K] Module.Dual K (L ⧸ A) := by
  let ψ : ↥A →ₗ[K] Module.Dual K (L ⧸ A) :=
    { toFun := fun a ↦ A.liftQ (ω a.val) fun b hb ↦
        LinearMap.mem_ker.mpr (hA.apply_eq_zero a.property hb)
      map_add' := fun a₁ a₂ ↦ A.linearMap_qext <| LinearMap.ext fun x ↦ by
        change ω (a₁.val + a₂.val) x = ω a₁.val x + ω a₂.val x; simp
      map_smul' := fun r a ↦ A.linearMap_qext <| LinearMap.ext fun x ↦ by
        change ω (r • a.val) x = r • ω a.val x; simp }
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero _).mpr fun a ha ↦
    Subtype.ext (hω.1 a.val fun x ↦ congrArg (fun φ : Module.Dual K (L ⧸ A) ↦ φ (A.mkQ x)) ha)
  have hfin : Module.finrank K ↥A = Module.finrank K (Module.Dual K (L ⧸ A)) := by
    have hq := Submodule.finrank_quotient_add_finrank A
    have hl := two_mul_finrank_of_isLagrangianSubmodule hω hA
    rw [Subspace.dual_finrank_eq]; omega
  exact LinearEquiv.ofBijective ψ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

private noncomputable def polarEquiv {ω : LinearMap.BilinForm K L} (hω : ω.Nondegenerate)
    {A N : Submodule K L} (hAlag : IsLagrangianSubmodule ω A) (hCompl : IsCompl A N) :
    L ≃ₗ[K] (L ⧸ A) × Module.Dual K (L ⧸ A) where
  toFun x := (A.mkQ x, dualIsoOfLagrangian hω hAlag (polarProjA hCompl x))
  invFun p := (polarSection hCompl p.1 : L) + ((dualIsoOfLagrangian hω hAlag).symm p.2 : L)
  map_add' _ _ := Prod.ext (map_add _ _ _) (by simp)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (by simp)
  left_inv x := by
    simp only [LinearEquiv.symm_apply_apply]; rw [add_comm]; exact polarProjA_add_section hCompl x
  right_inv p := Prod.ext
    (by simp only [map_add, polarSection_mkQ,
          mkQ_eq_zero_of_mem ((dualIsoOfLagrangian hω hAlag).symm p.2).property, add_zero])
    (by simp only [map_add, polarProjA_apply_N hCompl (polarSection hCompl p.1).property,
          polarProjA_apply_A hCompl, zero_add, LinearEquiv.apply_symm_apply])

private lemma converse_core {γ : ZMod 2} {ω : LinearMap.BilinForm K L}
    (hQF : IsQuasiFrobenius ℒ ω) (hhom : IsHomogeneousBilinForm ℒ γ ω)
    {A N : Submodule K L} (hpol : IsStrongPolarization ℒ ω A N)
    (𝒟 : ZMod 2 → Submodule K (Module.Dual K (L ⧸ A))) [DirectSum.Decomposition 𝒟]
    (h𝒟 : ∀ i (ξ : Module.Dual K (L ⧸ A)),
      ξ ∈ 𝒟 i ↔ IsHomogeneousDual (quotGrading ℒ A) (i + γ) ξ)
    (𝒢 : ZMod 2 → Submodule K ((L ⧸ A) × Module.Dual K (L ⧸ A))) [DirectSum.Decomposition 𝒢]
    (h𝒢 : ∀ i (x : (L ⧸ A) × Module.Dual K (L ⧸ A)),
      x ∈ 𝒢 i ↔ x.1 ∈ quotGrading ℒ A i ∧ x.2 ∈ 𝒟 i)
    (ρ : (L ⧸ A) →ₗ[K] Module.End K (Module.Dual K (L ⧸ A)))
    (hρ : let _ := decompositionQuotGrading ℒ
            hpol.isLagrangianIdeal_left.isGradedIdeal.isGradedSubmodule
          let _ := quotLieSuperalgebra ℒ hpol.isLagrangianIdeal_left.isGradedIdeal
          IsGradedLieSuperRep (quotGrading ℒ A) 𝒟 ρ)
    (hρ_eval : ∀ {i j : ZMod 2} {u : L ⧸ A} {ξ : Module.Dual K (L ⧸ A)} (v : L ⧸ A),
      u ∈ quotGrading ℒ A i → ξ ∈ 𝒟 j →
      ρ u ξ v = -(koszulSign i j • ξ (quotConnection ℒ ω hQF hpol.isLagrangianIdeal_left u v)))
    (ωT : LinearMap.BilinForm K ((L ⧸ A) × Module.Dual K (L ⧸ A)))
    (hωT : ∀ {i j : ZMod 2} {x y : (L ⧸ A) × Module.Dual K (L ⧸ A)},
      x ∈ 𝒢 i → y ∈ 𝒢 j → ωT x y = x.2 y.1 - koszulSign i j • y.2 x.1) :
    let _ := decompositionQuotGrading ℒ hpol.isLagrangianIdeal_left.isGradedIdeal.isGradedSubmodule
    let _ := quotLieSuperalgebra ℒ hpol.isLagrangianIdeal_left.isGradedIdeal
    ∃ (α : (L ⧸ A) →ₗ[K] (L ⧸ A) →ₗ[K] Module.Dual K (L ⧸ A))
      (hcoc : IsSuperTwoCocycle (quotGrading ℒ A) 𝒟 ρ α),
      IsCyclicTwoCocycle (quotGrading ℒ A) α ∧
      ∃ e : L ≃ₗ[K] (L ⧸ A) × Module.Dual K (L ⧸ A),
        let _ := mkExtLieSuperalgebra (quotGrading ℒ A) 𝒟 𝒢 h𝒢 ρ α hρ hcoc
        IsStronglyPolarizedQFIso ℒ 𝒢 ω ωT A N
          (LinearMap.range (LinearMap.inr K (L ⧸ A) (Module.Dual K (L ⧸ A))))
          (LinearMap.range (LinearMap.inl K (L ⧸ A) (Module.Dual K (L ⧸ A)))) e := by
  dsimp only
  have hA := hpol.isLagrangianIdeal_left; have hCompl := hpol.isCompl
  have hAgr := hA.isGradedIdeal.isGradedSubmodule; have hAlag := hA.isLagrangianSubmodule
  have hNgr := hpol.isGradedSubmodule_right; have hNlag := hpol.isLagrangianSubmodule_right
  let _ := decompositionQuotGrading ℒ hAgr; let _ := quotLieSuperalgebra ℒ hA.isGradedIdeal
  have htf := isTorsionFreeFlat_quotConnection ℒ hQF hhom hA
  let ψ := dualIsoOfLagrangian hQF.nondegenerate hAlag
  let s := polarSection hCompl; let pA := polarProjA hCompl
  have hψ_mkQ : ∀ (a : ↥A) (x : L), ψ a (A.mkQ x) = ω a.val x := fun _ _ ↦ rfl
  have hs_mkQ : ∀ u : L ⧸ A, A.mkQ (s u : L) = u := polarSection_mkQ hCompl
  have hpA_add : ∀ x : L, (pA x : L) + (s (A.mkQ x) : L) = x := polarProjA_add_section hCompl
  have hpA_mem : ∀ {i : ZMod 2} {x : L}, x ∈ ℒ i → (pA x : L) ∈ ℒ i :=
    polarProjA_mem ℒ hCompl hAgr hNgr
  have hs_mem : ∀ {i : ZMod 2} {u : L ⧸ A}, u ∈ quotGrading ℒ A i → (s u : L) ∈ ℒ i :=
    polarSection_mem ℒ hCompl hAgr hNgr
  have hpA_A : ∀ a : ↥A, pA a.val = a := polarProjA_apply_A hCompl
  have hpA_N : ∀ n : ↥N, pA n.val = 0 := fun n ↦ polarProjA_apply_N hCompl n.property
  have hψ_mem : ∀ {i : ZMod 2} {a : ↥A}, a.val ∈ ℒ i → ψ a ∈ 𝒟 i := by
    intro i a ha; rw [h𝒟 i, isHomogeneousDual_iff]; intro j u hu hne
    rcases mem_quotGrading_iff.mp hu with ⟨x, hx, rfl⟩; rw [hψ_mkQ]
    exact hhom.apply_eq_zero ha hx fun h ↦ hne (by
      calc j = (i + i) + j := by rcases eq_zero_or_eq_one i with rfl | rfl <;>
            simp [zmod2_one_add_one]
        _ = i + (i + j) := add_assoc i i j
        _ = i + γ := by rw [h])
  have hψ_mem_iff : ∀ (i : ZMod 2) (a : ↥A), a.val ∈ ℒ i ↔ ψ a ∈ 𝒟 i := fun i a ↦
    ⟨hψ_mem, fun hψa ↦ by
      let a0 : ↥A := ⟨proj ℒ i a.val, hAgr i a.val a.property⟩
      let a1 : ↥A := ⟨proj ℒ (i + 1) a.val, hAgr (i + 1) a.val a.property⟩
      have hasum : a = a0 + a1 := Subtype.ext (proj_add_proj_add_one ℒ i a.val).symm
      have ha1 : a1 = 0 := ψ.injective <| (map_zero ψ).symm ▸ eq_zero_of_mem_of_mem_add_one 𝒟
        (by rw [eq_sub_of_add_eq' (by rw [← map_add, ← hasum] : ψ a0 + ψ a1 = ψ a)]
            exact sub_mem hψa (hψ_mem (proj_mem ℒ i a.val))) (hψ_mem (proj_mem ℒ (i + 1) a.val))
      rw [show a = a0 by rw [hasum, ha1, add_zero]]; exact proj_mem ℒ i a.val⟩
  have hψ_bracket : ∀ {i j : ZMod 2} {x : L} {a : ↥A}, x ∈ ℒ i → a.val ∈ ℒ j →
      ψ ⟨bracket ℒ x a.val, hA.isGradedIdeal.bracket_mem_of_mem_right x a.property⟩ =
        ρ (A.mkQ x) (ψ a) := by
    intro i j x a hx ha; apply LinearMap.ext; intro v; rcases A.mkQ_surjective v with ⟨y, rfl⟩
    have hy : ∀ {k : ZMod 2} {z : L}, z ∈ ℒ k →
        ψ ⟨bracket ℒ x a.val, hA.isGradedIdeal.bracket_mem_of_mem_right x a.property⟩ (A.mkQ z) =
          ρ (A.mkQ x) (ψ a) (A.mkQ z) := by
      intro k z hz
      have hxu : A.mkQ x ∈ quotGrading ℒ A i := mem_quotGrading_iff.mpr ⟨x, hx, rfl⟩
      have hzv : A.mkQ z ∈ quotGrading ℒ A k := mem_quotGrading_iff.mpr ⟨z, hz, rfl⟩
      rw [hψ_mkQ, hρ_eval (A.mkQ z) hxu (hψ_mem ha)]
      rcases mem_quotGrading_iff.mp (htf.isConnection.apply_mem hxu hzv) with ⟨w, hw, hmkw⟩
      rw [← hmkw, hψ_mkQ, hQF.isSuperSkew.swap ha hw,
        show ω w a.val = quotPairing ω hAlag (quotConnection ℒ ω hQF hA (A.mkQ x) (A.mkQ z)) a from
          by rw [← hmkw, quotPairing_mkQ], quotPairing_quotConnection_mkQ ℒ ω hQF hA a hx hz,
        hQF.isSuperSkew.swap (bracket_mem_grading hx ha) hz]
      simp only [smul_neg, neg_neg, smul_smul, koszulSign_add_left, koszulSign_add_right]
      congr 1; congr 1
      rw [koszulSign_comm j i, mul_assoc (koszulSign i j), ← mul_assoc (koszulSign i j),
        koszulSign_mul_self, one_mul, mul_comm]
    rw [← proj_zero_add_proj_one ℒ y, map_add, map_add, map_add,
      hy (proj_mem ℒ 0 y), hy (proj_mem ℒ 1 y)]
  let α : (L ⧸ A) →ₗ[K] (L ⧸ A) →ₗ[K] Module.Dual K (L ⧸ A) :=
    LinearMap.mk₂ K (fun u v ↦ ψ (pA (bracket ℒ (s u : L) (s v : L))))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hα_apply : ∀ u v : L ⧸ A, α u v = ψ (pA (bracket ℒ (s u : L) (s v : L))) := fun _ _ ↦ rfl
  have hcoc : IsSuperTwoCocycle (quotGrading ℒ A) 𝒟 ρ α := by
    refine ⟨fun i j u v hu hv ↦ hψ_mem (hpA_mem (bracket_mem_grading (hs_mem hu) (hs_mem hv))),
      fun i j u v hu hv ↦ by
        rw [hα_apply, hα_apply, bracket_skew (hs_mem hu) (hs_mem hv), map_neg, map_neg,
          map_units_smul, map_units_smul_equiv],
      fun i j k u v w hu hv hw ↦ ?_⟩
    have hstep : ∀ {p q r : ZMod 2} {a b c : L ⧸ A},
        a ∈ quotGrading ℒ A p → b ∈ quotGrading ℒ A q → c ∈ quotGrading ℒ A r →
        ψ (pA (bracket ℒ (s a : L) (bracket ℒ (s b : L) (s c : L)))) =
          ρ a (α b c) - koszulSign p (q + r) • α (bracket (quotGrading ℒ A) b c) a := by
      intro p q r a b c ha hb hc
      have hsa := hs_mem ha; have hsb := hs_mem hb; have hsc := hs_mem hc
      have hbc : bracket ℒ (s b : L) (s c : L) =
          (pA (bracket ℒ (s b : L) (s c : L)) : L) + (s (bracket (quotGrading ℒ A) b c) : L) := by
        rw [show bracket (quotGrading ℒ A) b c = A.mkQ (bracket ℒ (s b : L) (s c : L)) by
          rw [← quotLieSuperalgebra_bracket_mkQ ℒ hA.isGradedIdeal, hs_mkQ, hs_mkQ]]
        exact (hpA_add _).symm
      conv_lhs => rw [hbc, map_add, map_add, map_add]
      have hm := hA.isGradedIdeal.bracket_mem_of_mem_right (s a : L)
        (pA (bracket ℒ (s b : L) (s c : L))).property
      rw [hpA_A ⟨_, hm⟩, hψ_bracket hsa (hpA_mem (bracket_mem_grading hsb hsc)), hs_mkQ,
        bracket_skew hsa (hs_mem (bracket_mem_grading hb hc)), map_neg, map_neg, map_units_smul,
        map_units_smul_equiv, sub_eq_add_neg]; rfl
    have hjac := congrArg (fun l : L ↦ ψ (pA l))
      (bracket_jacobi_cyclic ℒ (hs_mem hu) (hs_mem hv) (hs_mem hw))
    simp only [map_add, map_units_smul, map_units_smul_equiv, map_zero] at hjac
    rw [hstep hu hv hw, hstep hv hw hu, hstep hw hu hv] at hjac
    simp only [smul_sub, smul_smul, koszulSign_add_right, units_cancel_left] at hjac
    simp only [koszulSign_comm i j, koszulSign_comm j k, koszulSign_comm k i] at hjac
    simp only [smul_sub]; rw [← hjac]; abel
  have hcyc : IsCyclicTwoCocycle (quotGrading ℒ A) α := by
    intro i j k u v w hu hv hw
    have hval : ∀ {p q r : ZMod 2} {a b c : L ⧸ A},
        a ∈ quotGrading ℒ A p → b ∈ quotGrading ℒ A q → c ∈ quotGrading ℒ A r →
        koszulSign p r • α a b c =
          -(koszulSign r q • ω (s c : L) (bracket ℒ (s a : L) (s b : L))) := by
      intro p q r a b c ha hb hc
      conv_lhs => rw [hα_apply, ← hs_mkQ c, hψ_mkQ]
      have hωeq : ω (pA (bracket ℒ (s a : L) (s b : L)) : L) (s c : L) =
          ω (bracket ℒ (s a : L) (s b : L)) (s c : L) := by
        conv_rhs => rw [← hpA_add (bracket ℒ (s a : L) (s b : L))]
        rw [map_add, LinearMap.add_apply, hNlag.apply_eq_zero (s _).property (s c).property,
          add_zero]
      rw [hωeq, hQF.isSuperSkew.swap (bracket_mem_grading (hs_mem ha) (hs_mem hb)) (hs_mem hc),
        smul_neg, smul_smul, koszulSign_add_left, ← mul_assoc, koszulSign_mul_self, one_mul,
        koszulSign_comm q r]
    rw [hval hu hv hw, hval hw hu hv, hval hv hw hu]
    have hneg := congrArg Neg.neg
      ((isClosedSuperForm_iff ℒ).mp hQF.isClosed i j k _ _ _ (hs_mem hu) (hs_mem hv) (hs_mem hw))
    simp only [neg_add, neg_zero] at hneg; rw [← hneg]; abel
  let e := polarEquiv hQF.nondegenerate hAlag hCompl
  have he_apply : ∀ x : L, e x = (A.mkQ x, ψ (pA x)) := fun _ ↦ rfl
  let _ := mkExtLieSuperalgebra (quotGrading ℒ A) 𝒟 𝒢 h𝒢 ρ α hρ hcoc
  have he_mem : ∀ (i : ZMod 2) (x : L), x ∈ ℒ i ↔ e x ∈ 𝒢 i := fun i x ↦ by
    rw [he_apply, h𝒢]
    exact ⟨fun hx ↦ ⟨mem_quotGrading_iff.mpr ⟨x, hx, rfl⟩, hψ_mem (hpA_mem hx)⟩,
      fun ⟨h1, h2⟩ ↦ hpA_add x ▸ add_mem ((hψ_mem_iff i (pA x)).mpr h2) (hs_mem h1)⟩
  refine ⟨α, hcoc, hcyc, e, ?_⟩
  rw [isStronglyPolarizedQFIso_iff, isGradedLieSuperIso_iff]; refine ⟨⟨he_mem, ?_⟩, ?_, ?_, ?_⟩
  · intro x y
    have hbr_hom : ∀ {i j : ZMod 2} {x' y' : L}, x' ∈ ℒ i → y' ∈ ℒ j →
        e (bracket ℒ x' y') = bracket 𝒢 (e x') (e y') := by
      intro i j x' y' hx' hy'
      change e (bracket ℒ x' y') = extBracket (quotGrading ℒ A) 𝒟 ρ α (e x') (e y')
      rw [extBracket_apply_of_mem (quotGrading ℒ A) 𝒟 ρ α
        ((h𝒢 i _).mp ((he_mem i x').mp hx')).2 ((h𝒢 j _).mp ((he_mem j y').mp hy')).1]
      refine Prod.ext rfl ?_
      change ψ (pA (bracket ℒ x' y')) = ρ (A.mkQ x') (ψ (pA y')) -
        koszulSign i j • ρ (A.mkQ y') (ψ (pA x')) + α (A.mkQ x') (A.mkQ y')
      have hsplit : bracket ℒ x' y' = bracket ℒ (s (A.mkQ x') : L) (s (A.mkQ y') : L) +
          bracket ℒ (s (A.mkQ x') : L) (pA y' : L) +
          bracket ℒ (pA x' : L) (s (A.mkQ y') : L) := by
        conv_lhs => rw [← hpA_add x', ← hpA_add y']
        simp only [map_add, LinearMap.add_apply,
          hA.isAbelian hQF _ (pA x').property _ (pA y').property, zero_add]; abel
      rw [hsplit, map_add, map_add, map_add, map_add]
      have hsx' : (s (A.mkQ x') : L) ∈ ℒ i := hs_mem (mem_quotGrading_iff.mpr ⟨x', hx', rfl⟩)
      have hsy' : (s (A.mkQ y') : L) ∈ ℒ j := hs_mem (mem_quotGrading_iff.mpr ⟨y', hy', rfl⟩)
      have hm1 := hA.isGradedIdeal.bracket_mem_of_mem_right (s (A.mkQ x') : L) (pA y').property
      have hm2 := hA.isGradedIdeal.bracket_mem_of_mem_right (s (A.mkQ y') : L) (pA x').property
      rw [← hα_apply, hpA_A ⟨_, hm1⟩, hψ_bracket hsx' (hpA_mem hy'), hs_mkQ,
        bracket_skew (hpA_mem hx') hsy', map_neg, map_neg, map_units_smul, map_units_smul_equiv,
        hpA_A ⟨_, hm2⟩, hψ_bracket hsy' (hpA_mem hx'), hs_mkQ]; abel
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply, hbr_hom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y),
      hbr_hom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y), hbr_hom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y),
      hbr_hom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)]
  · intro x y
    have hω_hom : ∀ {i j : ZMod 2} {x' y' : L},
        x' ∈ ℒ i → y' ∈ ℒ j → ωT (e x') (e y') = ω x' y' := by
      intro i j x' y' hx' hy'
      rw [hωT ((he_mem i x').mp hx') ((he_mem j y').mp hy'), he_apply, he_apply, hψ_mkQ, hψ_mkQ]
      have h1 : ω (pA x' : L) (pA y' : L) = 0 :=
        hAlag.apply_eq_zero (pA x').property (pA y').property
      have h2 : ω (s (A.mkQ x') : L) (s (A.mkQ y') : L) = 0 :=
        hNlag.apply_eq_zero (s _).property (s _).property
      have h3 : ω (pA y' : L) x' = ω (pA y' : L) (s (A.mkQ x') : L) := by
        conv_lhs => rw [← hpA_add x']
        rw [map_add, hAlag.apply_eq_zero (pA y').property (pA x').property, zero_add]
      have h5 : ω (pA x' : L) y' = ω (pA x' : L) (s (A.mkQ y') : L) := by
        conv_lhs => rw [← hpA_add y']; rw [map_add, h1, zero_add]
      have h4 := hQF.isSuperSkew.swap
        (hs_mem (mem_quotGrading_iff.mpr ⟨x', hx', rfl⟩)) (hpA_mem hy')
      conv_rhs => rw [← hpA_add x', ← hpA_add y']
      simp only [map_add, LinearMap.add_apply, h1, h2, h3, h4, h5, zero_add, add_zero]; abel
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply, hω_hom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y),
      hω_hom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y), hω_hom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y),
      hω_hom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)]
  · ext ⟨u, ξ⟩
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_range,
      LinearMap.inr_apply]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ ⟨ψ ⟨a, ha⟩, by
        rw [← hfa, he_apply, mkQ_eq_zero_of_mem ha, hpA_A ⟨a, ha⟩]⟩,
      fun ⟨η, hη⟩ ↦ ⟨(ψ.symm η).val, (ψ.symm η).property, by
        rw [← hη, he_apply, mkQ_eq_zero_of_mem (ψ.symm η).property, hpA_A,
          LinearEquiv.apply_symm_apply]⟩⟩
  · ext ⟨u, ξ⟩
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_range,
      LinearMap.inl_apply]
    exact ⟨fun ⟨n, hn, hfn⟩ ↦ ⟨A.mkQ n, by rw [← hfn, he_apply, hpA_N ⟨n, hn⟩, map_zero]⟩,
      fun ⟨v, hv⟩ ↦ ⟨(s v : L), (s v).property, by rw [← hv, he_apply, hs_mkQ, hpA_N, map_zero]⟩⟩

/-- Converse `T*`-extension theorem: every finite-dimensional strongly polarized orthosymplectic
quasi-Frobenius Lie superalgebra `(L, ℒ, ω, A, N)` over a field `K` is isomorphic (as a strongly
polarized quasi-Frobenius Lie superalgebra) to a `T*`-extension of `(L ⧸ A, quotConnection)` by a
cyclic `2`-cocycle `α`. -/
theorem tStar_converse {ω : LinearMap.BilinForm K L}
    (hQF : IsOrthosymplecticQuasiFrobenius ℒ ω) {A N : Submodule K L}
    (hpol : IsStrongPolarization ℒ ω A N) :
    let _ := decompositionQuotGrading ℒ hpol.isLagrangianIdeal_left.isGradedIdeal.isGradedSubmodule
    let _ := quotLieSuperalgebra ℒ hpol.isLagrangianIdeal_left.isGradedIdeal
    have htf := isTorsionFreeFlat_quotConnection ℒ hQF.isQuasiFrobenius
      hQF.isOrthosymplectic.isHomogeneous hpol.isLagrangianIdeal_left
    ∃ (α : (L ⧸ A) →ₗ[K] (L ⧸ A) →ₗ[K] Module.Dual K (L ⧸ A))
      (hcoc : IsSuperTwoCocycle (quotGrading ℒ A) (dualGrading (quotGrading ℒ A))
        (dualConnRep (quotGrading ℒ A)
          (quotConnection ℒ ω hQF.isQuasiFrobenius hpol.isLagrangianIdeal_left)) α),
      IsCyclicTwoCocycle (quotGrading ℒ A) α ∧
      ∃ e : L ≃ₗ[K] (L ⧸ A) × Module.Dual K (L ⧸ A),
        let _ := tStarLieSuperalgebra (quotGrading ℒ A)
          (quotConnection ℒ ω hQF.isQuasiFrobenius hpol.isLagrangianIdeal_left) α
          htf.isConnection htf.isFlat hcoc
        IsStronglyPolarizedQFIso ℒ (tStarGrading (quotGrading ℒ A)) ω
          (tStarForm (quotGrading ℒ A)) A N
          (LinearMap.range (LinearMap.inr K (L ⧸ A) (Module.Dual K (L ⧸ A))))
          (LinearMap.range (LinearMap.inl K (L ⧸ A) (Module.Dual K (L ⧸ A)))) e := by
  let _ := decompositionQuotGrading ℒ hpol.isLagrangianIdeal_left.isGradedIdeal.isGradedSubmodule
  let _ := quotLieSuperalgebra ℒ hpol.isLagrangianIdeal_left.isGradedIdeal
  have htf := isTorsionFreeFlat_quotConnection ℒ hQF.isQuasiFrobenius
    hQF.isOrthosymplectic.isHomogeneous hpol.isLagrangianIdeal_left
  exact converse_core ℒ hQF.isQuasiFrobenius hQF.isOrthosymplectic.isHomogeneous hpol
    (dualGrading (quotGrading ℒ A)) (fun _ _ ↦ by simp only [mem_dualGrading_iff, add_zero])
    (tStarGrading (quotGrading ℒ A)) (fun _ _ ↦ mem_tStarGrading_iff)
    (dualConnRep _ _) (isGradedLieSuperRep_dualConnRep _ htf.isConnection htf.isFlat)
    (fun v hu hξ ↦ dualConnRep_apply_of_mem _ _ v hu hξ)
    (tStarForm (quotGrading ℒ A)) (fun hx hy ↦ tStarForm_apply_of_mem _ hx hy)

/-- Converse `Π T*`-extension theorem: every finite-dimensional strongly polarized periplectic
quasi-Frobenius Lie superalgebra `(L, ℒ, ω, A, N)` over a field `K` is isomorphic (as a strongly
polarized quasi-Frobenius Lie superalgebra) to a `Π T*`-extension of `(L ⧸ A, quotConnection)` by
a cyclic `2`-cocycle `β`. -/
theorem piTStar_converse {ω : LinearMap.BilinForm K L}
    (hQF : IsPeriplecticQuasiFrobenius ℒ ω) {A N : Submodule K L}
    (hpol : IsStrongPolarization ℒ ω A N) :
    let _ := decompositionQuotGrading ℒ hpol.isLagrangianIdeal_left.isGradedIdeal.isGradedSubmodule
    let _ := quotLieSuperalgebra ℒ hpol.isLagrangianIdeal_left.isGradedIdeal
    have htf := isTorsionFreeFlat_quotConnection ℒ hQF.isQuasiFrobenius
      hQF.isPeriplectic.isHomogeneous hpol.isLagrangianIdeal_left
    ∃ (β : (L ⧸ A) →ₗ[K] (L ⧸ A) →ₗ[K] Module.Dual K (L ⧸ A))
      (hcoc : IsSuperTwoCocycle (quotGrading ℒ A) (piDualGrading (quotGrading ℒ A))
        (piDualConnRep (quotGrading ℒ A)
          (quotConnection ℒ ω hQF.isQuasiFrobenius hpol.isLagrangianIdeal_left)) β),
      IsCyclicTwoCocycle (quotGrading ℒ A) β ∧
      ∃ e : L ≃ₗ[K] (L ⧸ A) × Module.Dual K (L ⧸ A),
        let _ := piTStarLieSuperalgebra (quotGrading ℒ A)
          (quotConnection ℒ ω hQF.isQuasiFrobenius hpol.isLagrangianIdeal_left) β
          htf.isConnection htf.isFlat hcoc
        IsStronglyPolarizedQFIso ℒ (piTStarGrading (quotGrading ℒ A)) ω
          (piTStarForm (quotGrading ℒ A)) A N
          (LinearMap.range (LinearMap.inr K (L ⧸ A) (Module.Dual K (L ⧸ A))))
          (LinearMap.range (LinearMap.inl K (L ⧸ A) (Module.Dual K (L ⧸ A)))) e := by
  let _ := decompositionQuotGrading ℒ hpol.isLagrangianIdeal_left.isGradedIdeal.isGradedSubmodule
  let _ := quotLieSuperalgebra ℒ hpol.isLagrangianIdeal_left.isGradedIdeal
  have htf := isTorsionFreeFlat_quotConnection ℒ hQF.isQuasiFrobenius
    hQF.isPeriplectic.isHomogeneous hpol.isLagrangianIdeal_left
  exact converse_core ℒ hQF.isQuasiFrobenius hQF.isPeriplectic.isHomogeneous hpol
    (piDualGrading (quotGrading ℒ A)) (fun _ _ ↦ mem_piDualGrading_iff)
    (piTStarGrading (quotGrading ℒ A)) (fun _ _ ↦ mem_piTStarGrading_iff)
    (piDualConnRep _ _) (isGradedLieSuperRep_piDualConnRep _ htf.isConnection htf.isFlat)
    (fun v hu hξ ↦ piDualConnRep_apply_of_mem _ _ v hu hξ)
    (piTStarForm (quotGrading ℒ A)) (fun hx hy ↦ piTStarForm_apply_of_mem _ hx hy)
end QuotientConnectionAndConverse

/-! ### Canonical non-vacuity witnesses -/

section Witnesses

/-- Every superspace `(V, 𝒱)` carries a canonical abelian Lie superalgebra structure with
identically zero superbracket. -/
@[instance_reducible] def abelianLieSuperalgebra {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] :
    LieSuperalgebra R 𝒱 where
  bracket := 0
  bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
  bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp

@[simp] theorem abelianLieSuperalgebra_bracket {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (𝒱 : ZMod 2 → Submodule R V) [DirectSum.Decomposition 𝒱] :
    (abelianLieSuperalgebra 𝒱).bracket = 0 := by rfl

/-- The trivial `T*`-extension of the `1`-dimensional purely even abelian Lie superalgebra `K` is
a strongly polarized orthosymplectic quasi-Frobenius Lie superalgebra of dimension `2 | 0`. -/
theorem trivialTStar_isStronglyPolarizedOrthosymplectic (K : Type*) [Field K] :
    let ℋ := purelyEvenGrading K K
    let _ := abelianLieSuperalgebra ℋ
    have htf := isTorsionFreeFlat_zero_of_bracket_eq_zero ℋ (abelianLieSuperalgebra_bracket ℋ)
    have hcoc := isSuperTwoCocycle_zero ℋ (dualGrading ℋ) (dualConnRep ℋ 0)
    let _ := tStarLieSuperalgebra ℋ 0 0 htf.isConnection htf.isFlat hcoc
    IsOrthosymplecticQuasiFrobenius (tStarGrading ℋ) (tStarForm ℋ) ∧
      IsStrongPolarization (tStarGrading ℋ) (tStarForm ℋ)
        (LinearMap.range (LinearMap.inr K K (Module.Dual K K)))
        (LinearMap.range (LinearMap.inl K K (Module.Dual K K))) := by
  let _ := abelianLieSuperalgebra (purelyEvenGrading K K)
  exact tStar_isStronglyPolarizedOrthosymplectic _ 0 0
    (isTorsionFreeFlat_zero_of_bracket_eq_zero _ (abelianLieSuperalgebra_bracket _))
    (isSuperTwoCocycle_zero _ _ _) (isCyclicTwoCocycle_zero _)

/-- The trivial `Π T*`-extension of the `1`-dimensional purely even abelian Lie superalgebra `K` is
a strongly polarized periplectic quasi-Frobenius Lie superalgebra of dimension `1 | 1`. -/
theorem trivialPiTStar_isStronglyPolarizedPeriplectic (K : Type*) [Field K] :
    let ℋ := purelyEvenGrading K K
    let _ := abelianLieSuperalgebra ℋ
    have htf := isTorsionFreeFlat_zero_of_bracket_eq_zero ℋ (abelianLieSuperalgebra_bracket ℋ)
    have hcoc := isSuperTwoCocycle_zero ℋ (piDualGrading ℋ) (piDualConnRep ℋ 0)
    let _ := piTStarLieSuperalgebra ℋ 0 0 htf.isConnection htf.isFlat hcoc
    IsPeriplecticQuasiFrobenius (piTStarGrading ℋ) (piTStarForm ℋ) ∧
      IsStrongPolarization (piTStarGrading ℋ) (piTStarForm ℋ)
        (LinearMap.range (LinearMap.inr K K (Module.Dual K K)))
        (LinearMap.range (LinearMap.inl K K (Module.Dual K K))) := by
  let _ := abelianLieSuperalgebra (purelyEvenGrading K K)
  exact piTStar_isStronglyPolarizedPeriplectic _ 0 0
    (isTorsionFreeFlat_zero_of_bracket_eq_zero _ (abelianLieSuperalgebra_bracket _))
    (isSuperTwoCocycle_zero _ _ _) (isCyclicTwoCocycle_zero _)
end Witnesses
end LieSuperalgebra
