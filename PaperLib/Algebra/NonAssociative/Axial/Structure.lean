module

public import PaperLib.Algebra.NonAssociative.Axial.JordanType
public import PaperLib.Algebra.NonAssociative.Axial.Matsuo

import Mathlib.Tactic.LinearCombination

/-!
# Axial Algebras, Eigenspace Projections, and the Hall–Segev–Shpectorov Theorem

General (not necessarily primitive) $\mathcal{F}$-axes, eigenspace component projections and their
submodule invariance under axis multiplication, axial and primitive axial algebras with perfection
and automatic symmetry of associating bilinear forms, and the Hall--Segev--Shpectorov theorem
establishing the existence and uniqueness of a normalized Frobenius form on every primitive axial
algebra of Jordan type $\mathcal{J}(\eta)$ over an arbitrary field.

## Main declarations

- `AxialAlgebra.IsAxis`, `AxialAlgebra.isPrimitiveAxis_iff_isAxis_and_eigenspace_one`,
  `AxialAlgebra.isCompl_eigenspace_diff`, `AxialAlgebra.eigenProj`,
  `AxialAlgebra.exists_finset_sum_eigenProj`, `AxialAlgebra.eigenProj_eq_of_sum`,
  `AxialAlgebra.eigenProj_one_eq_axisProj_smul`, `AxialAlgebra.eigenProj_mem_of_mul_mem`
- `AxialAlgebra.IsAxialAlgebra`, `AxialAlgebra.IsPrimitiveAxialAlgebra`,
  `AxialAlgebra.IsAxialAlgebra.span_mul_eq_top`,
  `AxialAlgebra.isSymm_of_mul_assoc_of_isPrimitiveAxialAlgebra`,
  `AxialAlgebra.isFrobeniusForm_iff_mul_assoc_of_isPrimitiveAxialAlgebra`
- `AxialAlgebra.existsUnique_frobeniusForm_jordanFusionLaw`, `AxialAlgebra.jordanFrobeniusForm`,
  `AxialAlgebra.isFrobeniusForm_jordanFrobeniusForm`,
  `AxialAlgebra.jordanFrobeniusForm_self_eq_one_of_mem`,
  `AxialAlgebra.jordanFrobeniusForm_axis_apply`, `AxialAlgebra.jordanFrobeniusForm_self_eq_one`,
  `AxialAlgebra.jordanFrobeniusForm_unique`
- `AxialAlgebra.Matsuo3C.isPrimitiveAxialAlgebra`,
  `AxialAlgebra.Matsuo3C.jordanFrobeniusForm_eq_frobeniusForm`,
  `AxialAlgebra.isAxis_prod_one`, `AxialAlgebra.isPrimitiveAxialAlgebra_prod`

## References

* Andrey Mamontov, Sergey Shpectorov, Victor Zhelyabin, *Radicals in primitive axial algebras*,
  arXiv:2602.11984 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace AxialAlgebra

private theorem isScalarTower_of_comm {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    IsScalarTower K A A :=
  ⟨fun r x y ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩

/-! ### 1. Axes, eigenspace component projections, and submodule invariance -/
section AxesAndProjections
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

/-- An element `a : A` is an $\mathcal{F}$-axis if $1 \in S$, $a \ne 0$, $a^2 = a$,
$A = \bigoplus_{\mu \in S} A_\mu(a)$, and $A_\mu(a) A_\nu(a) \subseteq
\bigoplus_{\omega \in \mu \star \nu} A_\omega(a)$ for all $\mu, \nu \in S$. -/
def IsAxis (F : FusionLaw K) (a : A) : Prop :=
  (1 : K) ∈ F.carrier ∧ a ≠ 0 ∧ a * a = a ∧ eigenspaceSum K a F.carrier = ⊤ ∧
  ∀ ⦃μ⦄, μ ∈ F.carrier → ∀ ⦃ν⦄, ν ∈ F.carrier →
    ∀ ⦃x⦄, x ∈ eigenspace K a μ → ∀ ⦃y⦄, y ∈ eigenspace K a ν →
      x * y ∈ eigenspaceSum K a (F.star μ ν)

/-- Definitional unfolding of `AxialAlgebra.IsAxis`. -/
theorem isAxis_def {F : FusionLaw K} {a : A} :
    IsAxis F a =
      ((1 : K) ∈ F.carrier ∧ a ≠ 0 ∧ a * a = a ∧ eigenspaceSum K a F.carrier = ⊤ ∧
      ∀ ⦃μ⦄, μ ∈ F.carrier → ∀ ⦃ν⦄, ν ∈ F.carrier →
        ∀ ⦃x⦄, x ∈ eigenspace K a μ → ∀ ⦃y⦄, y ∈ eigenspace K a ν →
          x * y ∈ eigenspaceSum K a (F.star μ ν)) := by rfl

/-- Characterization of `AxialAlgebra.IsAxis` by its five defining conditions. -/
@[simp, grind =] theorem isAxis_iff {F : FusionLaw K} {a : A} :
    IsAxis F a ↔
      (1 : K) ∈ F.carrier ∧ a ≠ 0 ∧ a * a = a ∧ eigenspaceSum K a F.carrier = ⊤ ∧
      ∀ ⦃μ⦄, μ ∈ F.carrier → ∀ ⦃ν⦄, ν ∈ F.carrier →
        ∀ ⦃x⦄, x ∈ eigenspace K a μ → ∀ ⦃y⦄, y ∈ eigenspace K a ν →
          x * y ∈ eigenspaceSum K a (F.star μ ν) := Iff.rfl

/-- For an $\mathcal{F}$-axis `a`, the eigenvalue `1` belongs to `F.carrier`. -/
theorem IsAxis.one_mem {F : FusionLaw K} {a : A} (ha : IsAxis F a) :
    (1 : K) ∈ F.carrier := ha.1

/-- Every $\mathcal{F}$-axis is nonzero. -/
theorem IsAxis.ne_zero {F : FusionLaw K} {a : A} (ha : IsAxis F a) :
    a ≠ 0 := ha.2.1

/-- Every $\mathcal{F}$-axis is idempotent: $a^2 = a$. -/
theorem IsAxis.mul_self {F : FusionLaw K} {a : A} (ha : IsAxis F a) :
    a * a = a := ha.2.2.1

/-- Every $\mathcal{F}$-axis satisfies `IsIdempotentElem a`. -/
theorem IsAxis.isIdempotentElem {F : FusionLaw K} {a : A} (ha : IsAxis F a) :
    IsIdempotentElem a := ha.2.2.1

/-- Semisimplicity of an $\mathcal{F}$-axis `a`: the eigenspaces over `F.carrier` span `A`. -/
theorem IsAxis.eigenspaceSum_eq_top {F : FusionLaw K} {a : A} (ha : IsAxis F a) :
    eigenspaceSum K a F.carrier = ⊤ := ha.2.2.2.1

/-- Fusion rule $A_\mu(a) A_\nu(a) \subseteq \bigoplus_{\omega \in \mu \star \nu} A_\omega(a)$
for an $\mathcal{F}$-axis `a`. -/
theorem IsAxis.mul_mem_eigenspaceSum {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {μ ν : K} (hμ : μ ∈ F.carrier) (hν : ν ∈ F.carrier)
    {x y : A} (hx : x ∈ eigenspace K a μ) (hy : y ∈ eigenspace K a ν) :
    x * y ∈ eigenspaceSum K a (F.star μ ν) := ha.2.2.2.2 hμ hν hx hy

/-- Every $\mathcal{F}$-axis `a` lies in its own $1$-eigenspace $A_1(a)$. -/
theorem IsAxis.self_mem_eigenspace_one {F : FusionLaw K} {a : A} (ha : IsAxis F a) :
    a ∈ eigenspace K a 1 := by
  rw [mem_eigenspace_iff, ha.mul_self, one_smul]

/-- Every primitive $\mathcal{F}$-axis is an $\mathcal{F}$-axis. -/
theorem IsPrimitiveAxis.isAxis {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a) :
    IsAxis F a :=
  ⟨ha.one_mem, ha.ne_zero, ha.mul_self, ha.eigenspaceSum_eq_top,
    fun _ hμ _ hν _ hx _ hy ↦ ha.mul_mem_eigenspaceSum hμ hν hx hy⟩

/-- An element `a : A` is a primitive $\mathcal{F}$-axis if and only if it is an $\mathcal{F}$-axis
whose $1$-eigenspace equals $K a$. -/
theorem isPrimitiveAxis_iff_isAxis_and_eigenspace_one {F : FusionLaw K} {a : A} :
    IsPrimitiveAxis F a ↔ IsAxis F a ∧ eigenspace K a 1 = K ∙ a := by
  rw [isPrimitiveAxis_iff, isAxis_iff]; tauto

/-- Internal direct-sum complement $A = A_\mu(a) \oplus \bigoplus_{\nu \in S \setminus \{\mu\}}
A_\nu(a)$ for an $\mathcal{F}$-axis `a` and $\mu \in S$. -/
theorem isCompl_eigenspace_diff {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {μ : K} (hμ : μ ∈ F.carrier) :
    IsCompl (eigenspace K a μ) (eigenspaceSum K a (F.carrier \ {μ})) := by
  refine IsCompl.mk (eigenspaceSum_singleton K a μ ▸
    disjoint_eigenspaceSum (by rw [Set.disjoint_singleton_left]; simp)) ?_
  rw [codisjoint_iff, ← eigenspaceSum_insert, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem hμ, ha.eigenspaceSum_eq_top]

/-- The `K`-linear eigenspace component projection $P_\mu(a) : A \to A$ onto $A_\mu(a)$ along
$\bigoplus_{\nu \in S \setminus \{\mu\}} A_\nu(a)$ when $\mu \in S$, and `0` when $\mu \notin S$. -/
noncomputable def eigenProj {F : FusionLaw K} {a : A} (ha : IsAxis F a) (μ : K) : A →ₗ[K] A := by
  classical
  exact if hμ : μ ∈ F.carrier then
    (eigenspace K a μ).projection (eigenspaceSum K a (F.carrier \ {μ}))
      (isCompl_eigenspace_diff ha hμ)
  else 0

private lemma eigenProj_of_mem {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {μ : K} (hμ : μ ∈ F.carrier) :
    eigenProj ha μ =
      (eigenspace K a μ).projection (eigenspaceSum K a (F.carrier \ {μ}))
        (isCompl_eigenspace_diff ha hμ) := by
  classical simp only [eigenProj, hμ, ↓reduceDIte]

private lemma eigenProj_of_notMem {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {μ : K} (hμ : μ ∉ F.carrier) :
    eigenProj ha μ = 0 := by
  classical simp only [eigenProj, hμ, ↓reduceDIte]

/-- Definitional unfolding of `AxialAlgebra.eigenProj` using classical decidability on
`F.carrier`. -/
theorem eigenProj_def {F : FusionLaw K} {a : A} (ha : IsAxis F a) (μ : K) :
    eigenProj ha μ =
      @dite _ (μ ∈ F.carrier) (Classical.propDecidable _)
        (fun hμ ↦ (eigenspace K a μ).projection (eigenspaceSum K a (F.carrier \ {μ}))
          (isCompl_eigenspace_diff ha hμ))
        (fun _ ↦ 0) := by
  by_cases hμ : μ ∈ F.carrier
  · simp only [eigenProj_of_mem ha hμ, hμ, ↓reduceDIte]
  · simp only [eigenProj_of_notMem ha hμ, hμ, ↓reduceDIte]

/-- For every $\mu \in K$ and $u \in A$, the component `eigenProj ha μ u` lies in $A_\mu(a)$. -/
theorem eigenProj_mem_eigenspace {F : FusionLaw K} {a : A} (ha : IsAxis F a) (μ : K) (u : A) :
    eigenProj ha μ u ∈ eigenspace K a μ := by
  by_cases hμ : μ ∈ F.carrier
  · rw [eigenProj_of_mem ha hμ]
    exact Submodule.projection_apply_mem (isCompl_eigenspace_diff ha hμ) u
  · rw [eigenProj_of_notMem ha hμ, LinearMap.zero_apply]; exact Submodule.zero_mem _

/-- Left multiplication by the axis `a` scales `eigenProj ha μ u` by $\mu$. -/
@[simp, grind =] theorem mul_eigenProj {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    (μ : K) (u : A) :
    a * eigenProj ha μ u = μ • eigenProj ha μ u :=
  (mem_eigenspace_iff K).mp (eigenProj_mem_eigenspace ha μ u)

/-- When $\mu \notin S$, the eigenspace projection `eigenProj ha μ` vanishes at every `u : A`. -/
@[simp, grind =] theorem eigenProj_eq_zero_of_notMem {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {μ : K} (hμ : μ ∉ F.carrier) (u : A) :
    eigenProj ha μ u = 0 := by
  rw [eigenProj_of_notMem ha hμ, LinearMap.zero_apply]

/-- On $A_\mu(a)$ with $\mu \in S$, `eigenProj ha μ` acts as the identity. -/
theorem eigenProj_eq_self_of_mem {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {μ : K} (hμ : μ ∈ F.carrier) {u : A} (hu : u ∈ eigenspace K a μ) :
    eigenProj ha μ u = u := by
  rw [eigenProj_of_mem ha hμ]
  exact Submodule.projection_apply_of_mem_left (isCompl_eigenspace_diff ha hμ) hu

/-- On $A_\nu(a)$ with $\nu \in S$ and $\mu \ne \nu$, `eigenProj ha μ` vanishes. -/
theorem eigenProj_eq_zero_of_mem_other {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {μ ν : K} (hν : ν ∈ F.carrier) (hμν : μ ≠ ν) {u : A} (hu : u ∈ eigenspace K a ν) :
    eigenProj ha μ u = 0 := by
  by_cases hμ : μ ∈ F.carrier
  · rw [eigenProj_of_mem ha hμ]
    exact Submodule.projection_apply_of_mem_right (isCompl_eigenspace_diff ha hμ)
      (mem_eigenspaceSum_of_mem K ⟨hν, hμν.symm⟩ hu)
  · exact eigenProj_eq_zero_of_notMem ha hμ u

/-- Uniqueness of eigenspace decomposition: if $u = \sum_{\nu \in S_0} v_\nu$ with $S_0 \subseteq S$
and $v_\nu \in A_\nu(a)$ for each $\nu \in S_0$, then `eigenProj ha μ u` recovers $v_\mu$ for
$\mu \in S_0$ and `0` otherwise. -/
theorem eigenProj_eq_of_sum [DecidableEq K] {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {S : Finset K} (hS : (S : Set K) ⊆ F.carrier) {v : K → A}
    (hv : ∀ ν ∈ S, v ν ∈ eigenspace K a ν) {u : A} (hsum : ∑ ν ∈ S, v ν = u) {μ : K} :
    eigenProj ha μ u = if μ ∈ S then v μ else 0 := by
  rw [← hsum, map_sum]
  have hterm : ∀ ν ∈ S, eigenProj ha μ (v ν) = if ν = μ then v ν else 0 := fun ν hνS ↦ by
    split_ifs with hνμ
    · subst hνμ; exact eigenProj_eq_self_of_mem ha (hS hνS) (hv ν hνS)
    · exact eigenProj_eq_zero_of_mem_other ha (hS hνS) (Ne.symm hνμ) (hv ν hνS)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Finite-support decomposition of any element `u : A` into its eigenspace projections along an
$\mathcal{F}$-axis `a`. -/
theorem exists_finset_sum_eigenProj {F : FusionLaw K} {a : A} (ha : IsAxis F a) (u : A) :
    ∃ S : Finset K, (S : Set K) ⊆ F.carrier ∧
      (∀ μ ∉ S, eigenProj ha μ u = 0) ∧ ∑ μ ∈ S, eigenProj ha μ u = u := by
  classical
  suffices hex : ∃ S : Finset K, (S : Set K) ⊆ F.carrier ∧
      ∃ v : K → A, (∀ μ ∈ S, v μ ∈ eigenspace K a μ) ∧ ∑ μ ∈ S, v μ = u by
    obtain ⟨S, hS, v, hv, hsum⟩ := hex
    refine ⟨S, hS, fun μ hμ ↦ ?_, ?_⟩
    · simp only [eigenProj_eq_of_sum ha hS hv hsum, hμ, ↓reduceIte]
    · rw [Finset.sum_congr rfl (g := v) fun μ hμ ↦ by
        simp only [eigenProj_eq_of_sum ha hS hv hsum, hμ, ↓reduceIte]]
      exact hsum
  have hu_mem : u ∈ eigenspaceSum K a F.carrier := ha.eigenspaceSum_eq_top ▸ Submodule.mem_top
  refine eigenspaceSum_induction K
    (motive := fun w ↦ ∃ S : Finset K, (S : Set K) ⊆ F.carrier ∧
      ∃ v : K → A, (∀ μ ∈ S, v μ ∈ eigenspace K a μ) ∧ ∑ μ ∈ S, v μ = w) hu_mem
    (fun μ hμ y hy ↦ ⟨{μ}, by simpa using hμ, fun _ ↦ y,
      fun ν hν ↦ by rw [Finset.mem_singleton.mp hν]; exact hy, by simp⟩)
    ⟨∅, by simp, 0, by simp, by simp⟩ ?_
  rintro y z ⟨S₁, hS₁, v₁, hv₁, rfl⟩ ⟨S₂, hS₂, v₂, hv₂, rfl⟩
  refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂,
    fun μ ↦ (if μ ∈ S₁ then v₁ μ else 0) + (if μ ∈ S₂ then v₂ μ else 0),
    fun μ _ ↦ Submodule.add_mem _
      (by split_ifs with h₁; exacts [hv₁ μ h₁, Submodule.zero_mem _])
      (by split_ifs with h₂; exacts [hv₂ μ h₂, Submodule.zero_mem _]), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- For a primitive $\mathcal{F}$-axis `a`, the $1$-eigenspace projection equals scalar
multiplication of `a` by the axis projection functional `axisProj ha`. -/
@[grind =] theorem eigenProj_one_eq_axisProj_smul {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) (u : A) :
    eigenProj ha.isAxis 1 u = axisProj ha u • a := by
  have hu : u = axisProj ha u • a + (u - axisProj ha u • a) := by abel
  nth_rw 1 [hu]
  rw [map_add,
    eigenProj_eq_self_of_mem ha.isAxis ha.one_mem
      (Submodule.smul_mem _ _ ha.self_mem_eigenspace_one)]
  have hzero : eigenProj ha.isAxis 1 (u - axisProj ha u • a) = 0 := by
    rw [eigenProj_of_mem ha.isAxis ha.one_mem]
    exact Submodule.projection_apply_of_mem_right (isCompl_eigenspace_diff ha.isAxis ha.one_mem)
      (sub_axisProj_smul_mem ha u)
  rw [hzero, add_zero]

private lemma mem_of_sum_eigenspace_mem {a : A} {I : Submodule K A}
    (hI : ∀ x ∈ I, a * x ∈ I) :
    ∀ (S : Finset K) {v : K → A},
      (∀ μ ∈ S, v μ ∈ eigenspace K a μ) → ∑ μ ∈ S, v μ ∈ I → ∀ μ ∈ S, v μ ∈ I := by
  classical
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert ν S hν ih =>
    intro v hv hw
    rw [Finset.sum_insert hν] at hw
    set s := ∑ μ ∈ S, v μ
    have hmul : a * (v ν + s) - ν • (v ν + s) ∈ I :=
      I.sub_mem (hI (v ν + s) hw) (I.smul_mem ν hw)
    have hdiff : a * (v ν + s) - ν • (v ν + s) = ∑ μ ∈ S, (μ - ν) • v μ := by
      rw [mul_add, (mem_eigenspace_iff K).mp (hv ν (Finset.mem_insert_self ν S)),
        Finset.mul_sum, Finset.sum_congr rfl fun μ hμ ↦
          (mem_eigenspace_iff K).mp (hv μ (Finset.mem_insert_of_mem hμ)),
        smul_add, Finset.smul_sum]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [hdiff] at hmul
    have hih := ih (v := fun μ ↦ (μ - ν) • v μ)
      (fun μ hμ ↦ Submodule.smul_mem _ _ (hv μ (Finset.mem_insert_of_mem hμ))) hmul
    have hS_mem : ∀ μ ∈ S, v μ ∈ I := fun μ hμ ↦ by
      have hne : μ - ν ≠ 0 := sub_ne_zero.mpr (fun h ↦ hν (h ▸ hμ))
      simpa only [inv_smul_smul₀ hne] using I.smul_mem (μ - ν)⁻¹ (hih μ hμ)
    have hs_mem : s ∈ I := I.sum_mem hS_mem
    have hν_mem : v ν ∈ I := by
      simpa only [add_sub_cancel_right] using I.sub_mem hw hs_mem
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμS
    · exact hν_mem
    · exact hS_mem μ hμS

/-- Submodule component invariance: if a `K`-submodule `I` of `A` is invariant under left
multiplication by an $\mathcal{F}$-axis `a`, then `I` contains every eigenspace projection
`eigenProj ha μ u` of every element `u ∈ I`. -/
theorem eigenProj_mem_of_mul_mem {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {I : Submodule K A} (hI : ∀ x ∈ I, a * x ∈ I) {u : A} (hu : u ∈ I) (μ : K) :
    eigenProj ha μ u ∈ I := by
  classical
  obtain ⟨S, -, hzero, hsum⟩ := exists_finset_sum_eigenProj ha u
  by_cases hμ : μ ∈ S
  · exact mem_of_sum_eigenspace_mem hI S (fun ν _ ↦ eigenProj_mem_eigenspace ha ν u)
      (hsum.symm ▸ hu) μ hμ
  · rw [hzero μ hμ]; exact I.zero_mem
end AxesAndProjections

/-! ### 2. Axial algebras, perfection, and automatic symmetry of associating forms -/
section AxialAlgebras
/-- A commutative `K`-algebra `A` is an $\mathcal{F}$-axial algebra generated by `X : Set A` if
every `a ∈ X` is an $\mathcal{F}$-axis and `X` generates `A` as a non-unital `K`-algebra. -/
def IsAxialAlgebra (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] (F : FusionLaw K) (X : Set A) : Prop :=
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  (∀ a ∈ X, IsAxis F a) ∧ NonUnitalAlgebra.adjoin K X = ⊤

/-- A commutative `K`-algebra `A` is a primitive $\mathcal{F}$-axial algebra generated by
`X : Set A` if every `a ∈ X` is a primitive $\mathcal{F}$-axis and `X` generates `A` as a
non-unital `K`-algebra. -/
def IsPrimitiveAxialAlgebra (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
    [Module K A] [SMulCommClass K A A] (F : FusionLaw K) (X : Set A) : Prop :=
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  (∀ a ∈ X, IsPrimitiveAxis F a) ∧ NonUnitalAlgebra.adjoin K X = ⊤

section WithScalarTower
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
/-- Definitional unfolding of `AxialAlgebra.IsAxialAlgebra`. -/
theorem isAxialAlgebra_def {F : FusionLaw K} {X : Set A} :
    IsAxialAlgebra K F X = ((∀ a ∈ X, IsAxis F a) ∧ NonUnitalAlgebra.adjoin K X = ⊤) := by rfl

/-- Characterization of `AxialAlgebra.IsAxialAlgebra` via axis membership and `adjoin = ⊤`. -/
@[simp, grind =] theorem isAxialAlgebra_iff {F : FusionLaw K} {X : Set A} :
    IsAxialAlgebra K F X ↔ (∀ a ∈ X, IsAxis F a) ∧ NonUnitalAlgebra.adjoin K X = ⊤ := by rfl

/-- In an $\mathcal{F}$-axial algebra generated by `X`, `NonUnitalAlgebra.adjoin K X = ⊤`. -/
theorem IsAxialAlgebra.adjoin_eq_top {F : FusionLaw K} {X : Set A}
    (hX : IsAxialAlgebra K F X) : NonUnitalAlgebra.adjoin K X = ⊤ := hX.2

/-- Definitional unfolding of `AxialAlgebra.IsPrimitiveAxialAlgebra`. -/
theorem isPrimitiveAxialAlgebra_def {F : FusionLaw K} {X : Set A} :
    IsPrimitiveAxialAlgebra K F X =
      ((∀ a ∈ X, IsPrimitiveAxis F a) ∧ NonUnitalAlgebra.adjoin K X = ⊤) := by rfl

/-- Characterization of `AxialAlgebra.IsPrimitiveAxialAlgebra` via primitive axes and
`adjoin = ⊤`. -/
@[simp, grind =] theorem isPrimitiveAxialAlgebra_iff {F : FusionLaw K} {X : Set A} :
    IsPrimitiveAxialAlgebra K F X ↔
      (∀ a ∈ X, IsPrimitiveAxis F a) ∧ NonUnitalAlgebra.adjoin K X = ⊤ := by rfl

/-- In a primitive $\mathcal{F}$-axial algebra generated by `X`,
`NonUnitalAlgebra.adjoin K X = ⊤`. -/
theorem IsPrimitiveAxialAlgebra.adjoin_eq_top {F : FusionLaw K} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K F X) : NonUnitalAlgebra.adjoin K X = ⊤ := hX.2
end WithScalarTower

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]
/-- Every generator `a ∈ X` of an $\mathcal{F}$-axial algebra is an $\mathcal{F}$-axis. -/
theorem IsAxialAlgebra.isAxis {F : FusionLaw K} {X : Set A}
    (hX : IsAxialAlgebra K F X) {a : A} (ha : a ∈ X) : IsAxis F a := hX.1 a ha

/-- Structural induction on elements of an $\mathcal{F}$-axial algebra generated by `X`. -/
theorem IsAxialAlgebra.induction {F : FusionLaw K} {X : Set A}
    (hX : IsAxialAlgebra K F X) {motive : A → Prop}
    (mem : ∀ a ∈ X, motive a) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (smul : ∀ (r : K) (x : A), motive x → motive (r • x)) (u : A) : motive u := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  have hu : u ∈ NonUnitalAlgebra.adjoin K X := hX.2 ▸ NonUnitalAlgebra.mem_top
  exact NonUnitalAlgebra.adjoin_induction (p := fun x _ ↦ motive x)
    (fun a ha ↦ mem a ha) (fun x y _ _ hx hy ↦ add x y hx hy) zero
    (fun x y _ _ hx hy ↦ mul x y hx hy) (fun r x _ hx ↦ smul r x hx) hu

/-- Every generator `a ∈ X` of a primitive $\mathcal{F}$-axial algebra is a primitive
$\mathcal{F}$-axis. -/
theorem IsPrimitiveAxialAlgebra.isPrimitiveAxis {F : FusionLaw K} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K F X) {a : A} (ha : a ∈ X) : IsPrimitiveAxis F a := hX.1 a ha

/-- Every primitive $\mathcal{F}$-axial algebra is an $\mathcal{F}$-axial algebra. -/
theorem IsPrimitiveAxialAlgebra.isAxialAlgebra {F : FusionLaw K} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K F X) : IsAxialAlgebra K F X :=
  ⟨fun _ ha ↦ (hX.isPrimitiveAxis ha).isAxis, hX.2⟩

/-- Structural induction on elements of a primitive $\mathcal{F}$-axial algebra generated by `X`. -/
theorem IsPrimitiveAxialAlgebra.induction {F : FusionLaw K} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K F X) {motive : A → Prop}
    (mem : ∀ a ∈ X, motive a) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (smul : ∀ (r : K) (x : A), motive x → motive (r • x)) (u : A) : motive u :=
  hX.isAxialAlgebra.induction mem zero add mul smul u

/-- Perfection of axial algebras: every $\mathcal{F}$-axial algebra `A` equals its square $A^2 =
\mathrm{span}_K\{x y : x, y \in A\}$. -/
theorem IsAxialAlgebra.span_mul_eq_top {F : FusionLaw K} {X : Set A}
    (hX : IsAxialAlgebra K F X) :
    Submodule.span K {z : A | ∃ x y : A, z = x * y} = ⊤ := by
  rw [eq_top_iff]; intro u _
  exact hX.induction (motive := fun w ↦ w ∈ Submodule.span K {z : A | ∃ x y : A, z = x * y})
    (fun a ha ↦ Submodule.subset_span ⟨a, a, (hX.isAxis ha).mul_self.symm⟩)
    (Submodule.zero_mem _)
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    (fun x y _ _ ↦ Submodule.subset_span ⟨x, y, rfl⟩)
    (fun r _ hx ↦ Submodule.smul_mem _ r hx) u

/-- Automatic symmetry: on any primitive $\mathcal{F}$-axial algebra, every `K`-bilinear form `B`
associating with the algebra product ($B(u v, w) = B(u, v w)$) is automatically symmetric. -/
theorem isSymm_of_mul_assoc_of_isPrimitiveAxialAlgebra {F : FusionLaw K} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hassoc : ∀ u v w : A, B (u * v) w = B u (v * w)) : B.IsSymm := by
  have hgen : ∀ a ∈ X, ∀ y : A, B a y = B y a := fun a haX y ↦ by
    have ha := hX.isPrimitiveAxis haX
    refine eigenspaceSum_induction K (motive := fun z ↦ B a z = B z a)
      (ha.eigenspaceSum_eq_top ▸ Submodule.mem_top) (fun μ _ z hz ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    by_cases hμ1 : μ = 1
    · subst hμ1
      rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨r, rfl⟩; simp only [map_smul, LinearMap.smul_apply]
    · have hleft : B a z = 0 := by
        have h1 : B a z = μ * B a z := by
          nth_rw 1 [← ha.mul_self]
          rw [hassoc a a z, (mem_eigenspace_iff K).mp hz, map_smul, smul_eq_mul]
        exact (mul_eq_zero.mp (by linear_combination h1 : (1 - μ) * B a z = 0)).resolve_left
          (sub_ne_zero.mpr (Ne.symm hμ1))
      have hright : B z a = 0 := by
        have h2 : B z a = μ * B z a := by
          nth_rw 1 [← ha.mul_self]
          rw [← hassoc z a a, mul_comm z a, (mem_eigenspace_iff K).mp hz,
            LinearMap.map_smul₂, smul_eq_mul]
        exact (mul_eq_zero.mp (by linear_combination h2 : (1 - μ) * B z a = 0)).resolve_left
          (sub_ne_zero.mpr (Ne.symm hμ1))
      rw [hleft, hright]
  refine ⟨fun x y ↦ hX.induction (motive := fun u ↦ ∀ w : A, B u w = B w u)
    hgen (fun _ ↦ by simp)
    (fun _ _ h₁ h₂ w ↦ by simp only [map_add, LinearMap.add_apply, h₁ w, h₂ w])
    (fun u v hu _ w ↦ ?_)
    (fun r _ hu w ↦ by simp only [map_smul, LinearMap.smul_apply, hu w]) x y⟩
  calc B (u * v) w = B u (v * w) := hassoc u v w
    _ = B (v * w) u := hu (v * w)
    _ = B (w * v) u := by rw [mul_comm v w]
    _ = B w (v * u) := hassoc w v u
    _ = B w (u * v) := by rw [mul_comm v u]

/-- On a primitive $\mathcal{F}$-axial algebra, a `K`-bilinear form `B` is a Frobenius form if and
only if it associates with multiplication ($B(u v, w) = B(u, v w)$ for all $u, v, w \in A$). -/
theorem isFrobeniusForm_iff_mul_assoc_of_isPrimitiveAxialAlgebra {F : FusionLaw K} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A} :
    IsFrobeniusForm B ↔ ∀ u v w : A, B (u * v) w = B u (v * w) :=
  ⟨fun hB ↦ hB.mul_left, fun hassoc ↦
    isFrobeniusForm_iff.mpr ⟨isSymm_of_mul_assoc_of_isPrimitiveAxialAlgebra hX hassoc, hassoc⟩⟩
end AxialAlgebras

/-! ### 3. Hall–Segev–Shpectorov Frobenius form theorem for Jordan-type axial algebras -/
section HallSegevShpectorov
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A]
  [Module K A] [SMulCommClass K A A]

private lemma span_ge_top_of_mul_mem {F : FusionLaw K} {X T : Set A}
    (hAX : IsPrimitiveAxialAlgebra K F X) (hXT : X ⊆ T)
    (hmul : ∀ {a b : A}, a ∈ T → b ∈ T → a * b ∈ Submodule.span K T) :
    ⊤ ≤ Submodule.span K T := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  intro u _
  refine hAX.induction (motive := fun w ↦ w ∈ Submodule.span K T)
    (fun a ha ↦ Submodule.subset_span (hXT ha))
    (Submodule.zero_mem _)
    (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    (fun x y hx hy ↦ ?_)
    (fun r _ hx ↦ Submodule.smul_mem _ r hx) u
  refine Submodule.span_induction (p := fun w _ ↦ w * y ∈ Submodule.span K T)
    (fun w hw ↦ Submodule.span_induction (p := fun z _ ↦ w * z ∈ Submodule.span K T)
      (fun _ hz ↦ hmul hw hz) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h) hy)
    (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h) hx

private lemma frobeniusForm_unique_of_isPrimitiveAxialAlgebra {F : FusionLaw K} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K F X) {B₁ B₂ : LinearMap.BilinForm K A}
    (hB₁ : IsFrobeniusForm B₁) (hB₂ : IsFrobeniusForm B₂)
    (heq : ∀ a ∈ X, B₁ a a = B₂ a a) : B₁ = B₂ := by
  set D : LinearMap.BilinForm K A := B₁ - B₂
  have hD : IsFrobeniusForm D := isFrobeniusForm_iff.mpr
    ⟨hB₁.isSymm.sub hB₂.isSymm, fun x y z ↦ by
      simp only [D, LinearMap.sub_apply, hB₁.mul_left, hB₂.mul_left]⟩
  have hrad : ∀ u : A, u ∈ frobeniusRadical D :=
    hX.induction (motive := fun w ↦ w ∈ frobeniusRadical D)
      (fun a haX ↦ mem_frobeniusRadical_iff.mpr fun y ↦ by
        rw [frobenius_axis_apply hD (hX.isPrimitiveAxis haX) y]
        simp only [D, LinearMap.sub_apply, heq a haX, sub_self, mul_zero])
      (frobeniusRadical D).zero_mem
      (fun _ _ h₁ h₂ ↦ (frobeniusRadical D).add_mem h₁ h₂)
      (fun _ y h₁ _ ↦ frobeniusRadical_mul_mem_left hD h₁ y)
      (fun r _ h₁ ↦ (frobeniusRadical D).smul_mem r h₁)
  ext x y
  exact sub_eq_zero.mp ((mem_frobeniusRadical_iff.mp (hrad x)) y)

private inductive MiyamotoClosure {η : K} (hη0 : η ≠ 0) (hη1 : η ≠ 1) (X : Set A) : A → Prop
  | base {a : A} : a ∈ X → MiyamotoClosure hη0 hη1 X a
  | step {a b : A} (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) :
      MiyamotoClosure hη0 hη1 X a → MiyamotoClosure hη0 hη1 X b →
        MiyamotoClosure hη0 hη1 X (miyamoto ha b)

private lemma miyamotoClosure_isPrimitiveAxis {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X)
    {a : A} (ha : MiyamotoClosure hη0 hη1 X a) :
    IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a := by
  induction ha with
  | base hx => exact hX.isPrimitiveAxis hx
  | step ha' _ _ _ ihb => exact ha'.miyamoto ihb

private lemma axisProj_miyamoto_apply {G : GradedFusionLaw K} {a b : A}
    (ha : IsPrimitiveAxis G.toFusionLaw a) (hb : IsPrimitiveAxis G.toFusionLaw b) (y : A) :
    axisProj (ha.miyamoto hb) (miyamoto ha y) = axisProj hb y := by
  have hmap : ∀ {S : Set K} {z : A},
      z ∈ eigenspaceSum K b S → miyamoto ha z ∈ eigenspaceSum K (miyamoto ha b) S :=
    fun {S z} hz ↦ eigenspaceSum_induction K
      (motive := fun w ↦ miyamoto ha w ∈ eigenspaceSum K (miyamoto ha b) S) hz
      (fun μ hμ w hw ↦ mem_eigenspaceSum_of_mem K hμ <| (mem_eigenspace_iff K).mpr
        (by rw [← miyamoto_mul, (mem_eigenspace_iff K).mp hw, map_smul]))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
  apply axisProj_eq_of_sub_smul_mem (ha.miyamoto hb)
  have hsub : miyamoto ha y - axisProj hb y • miyamoto ha b =
      miyamoto ha (y - axisProj hb y • b) := by rw [map_sub, map_smul]
  rw [hsub]; exact hmap (sub_axisProj_smul_mem hb y)

private lemma exists_frobeniusForm_char_ne_two (h2 : (2 : K) ≠ 0)
    {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X) :
    ∃ B : LinearMap.BilinForm K A, IsFrobeniusForm B ∧
      ∀ {d : A} (hd : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw d) (y : A),
        B d y = axisProj hd y := by
  let _ : NeZero (2 : K) := ⟨h2⟩
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  set barX : Set A := {a | MiyamotoClosure hη0 hη1 X a}
  have hbarX : ∀ {a : A}, a ∈ barX → IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a :=
    fun ha ↦ miyamotoClosure_isPrimitiveAxis hAX ha
  have hmul_jordan : ∀ {a : A} (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
      (x : A), a * x = axisProj ha x • a + η • jordanEtaPart ha x := fun {a} ha x ↦ by
    have hx := eq_axisProj_add_jordanParts ha x
    have ha0 : a * jordanZeroPart ha x = 0 := by
      have h := (mem_eigenspace_iff K).mp (jordanZeroPart_mem ha x); rwa [zero_smul] at h
    nth_rw 1 [hx]
    rw [mul_add, mul_add, mul_smul_comm, ha.mul_self, ha0,
      (mem_eigenspace_iff K).mp (jordanEtaPart_mem ha x), add_zero]
  have hmiy_jordan : ∀ {a : A} (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
      (x : A), miyamoto ha x = axisProj ha x • a + jordanZeroPart ha x - jordanEtaPart ha x :=
    fun {a} ha x ↦ by
      have hpos1 : a ∈ posSubspace (jordanFusionLaw η hη0 hη1) a :=
        posSubspace_def (jordanFusionLaw η hη0 hη1) a ▸
          mem_eigenspaceSum_of_mem K (by simp) ha.self_mem_eigenspace_one
      have hpos0 : jordanZeroPart ha x ∈ posSubspace (jordanFusionLaw η hη0 hη1) a :=
        posSubspace_def (jordanFusionLaw η hη0 hη1) a ▸
          mem_eigenspaceSum_of_mem K (by simp) (jordanZeroPart_mem ha x)
      have hnegη : jordanEtaPart ha x ∈ negSubspace (jordanFusionLaw η hη0 hη1) a :=
        negSubspace_def (jordanFusionLaw η hη0 hη1) a ▸
          mem_eigenspaceSum_of_mem K (by simp) (jordanEtaPart_mem ha x)
      nth_rw 1 [eq_axisProj_add_jordanParts ha x]
      rw [map_add, map_add, map_smul, miyamoto_apply_of_mem_posSubspace ha hpos1,
        miyamoto_apply_of_mem_posSubspace ha hpos0, miyamoto_apply_of_mem_negSubspace ha hnegη,
        sub_eq_add_neg]
  have hspan_top : ⊤ ≤ Submodule.span K barX :=
    span_ge_top_of_mul_mem hAX (fun _ ha ↦ MiyamotoClosure.base ha) fun {a b} haX hbX ↦ by
      have ha := hbarX haX
      have hdiff : b - miyamoto ha b = (2 : K) • jordanEtaPart ha b := by
        nth_rw 1 [eq_axisProj_add_jordanParts ha b]
        rw [hmiy_jordan ha b, two_smul]
        abel
      have hη_part : η • jordanEtaPart ha b = (2⁻¹ * η) • (b - miyamoto ha b) := by
        rw [hdiff, smul_smul, show (2⁻¹ * η) * 2 = η by field_simp]
      have hformula : a * b =
          axisProj ha b • a + (2⁻¹ * η) • b - (2⁻¹ * η) • miyamoto ha b := by
        rw [hmul_jordan ha b, hη_part, smul_sub]; abel
      rw [hformula]
      exact Submodule.sub_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span haX))
          (Submodule.smul_mem _ _ (Submodule.subset_span hbX)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (MiyamotoClosure.step ha haX hbX)))
  let e := Module.Basis.ofSpan (K := K) (V := A) hspan_top
  have he : ∀ i, IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw (e i) :=
    fun i ↦ hbarX (Module.Basis.ofSpan_subset hspan_top (Set.mem_range_self i))
  set B : LinearMap.BilinForm K A := e.constr K (fun i ↦ axisProj (he i))
  have hB_symm : B.IsSymm := (LinearMap.BilinForm.isSymm_iff_basis e).mpr fun i j ↦ by
    simp only [B, Module.Basis.constr_basis]; exact axisProj_symm (he i) (he j)
  have hB_axis : ∀ {d : A} (hd : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw d)
      (y : A), B d y = axisProj hd y := fun {d} hd y ↦ by
    have hφ : B d = axisProj hd := e.ext fun i ↦ by
      rw [hB_symm.eq d (e i)]; simp only [B, Module.Basis.constr_basis]
      exact axisProj_symm (he i) hd
    exact LinearMap.congr_fun hφ y
  have hB_miy : ∀ {a : A} (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
      (x y : A), B (miyamoto ha x) (miyamoto ha y) = B x y := fun {a} ha x y ↦ by
    let φ₁ : A →ₗ[K] K := (B.flip (miyamoto ha y)).comp (miyamoto ha).toLinearMap
    let φ₂ : A →ₗ[K] K := B.flip y
    have hφ : φ₁ = φ₂ := e.ext fun i ↦ by
      change B (miyamoto ha (e i)) (miyamoto ha y) = B (e i) y
      rw [hB_axis (ha.miyamoto (he i)), hB_axis (he i), axisProj_miyamoto_apply ha (he i) y]
    exact LinearMap.congr_fun hφ x
  have hB_orth : ∀ {a : A} (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
      {x₀ yη : A}, x₀ ∈ eigenspace K a 0 → yη ∈ eigenspace K a η → B x₀ yη = 0 :=
    fun {a} ha {x₀ yη} hx₀ hyη ↦ by
      have hpos : x₀ ∈ posSubspace (jordanFusionLaw η hη0 hη1) a :=
        posSubspace_def (jordanFusionLaw η hη0 hη1) a ▸
          mem_eigenspaceSum_of_mem K (by simp) hx₀
      have hneg : yη ∈ negSubspace (jordanFusionLaw η hη0 hη1) a :=
        negSubspace_def (jordanFusionLaw η hη0 hη1) a ▸
          mem_eigenspaceSum_of_mem K (by simp) hyη
      have heq := hB_miy ha x₀ yη
      rw [miyamoto_apply_of_mem_posSubspace ha hpos,
        miyamoto_apply_of_mem_negSubspace ha hneg, map_neg] at heq
      exact mul_left_cancel₀ h2 (by rw [mul_zero]; linear_combination -heq)
  have hB_mul_barX : ∀ {a : A}, a ∈ barX → ∀ x y : A, B (a * x) y = B x (a * y) :=
    fun {a} haX x y ↦ by
      have ha := hbarX haX
      have ha_y0 : B a (jordanZeroPart ha y) = 0 := by
        rw [hB_axis ha]
        exact axisProj_eq_zero_of_mem_eigenspace ha (by simp) zero_ne_one (jordanZeroPart_mem ha y)
      have ha_yη : B a (jordanEtaPart ha y) = 0 := by
        rw [hB_axis ha]
        exact axisProj_eq_zero_of_mem_eigenspace ha (by simp) hη1 (jordanEtaPart_mem ha y)
      have hx0_a : B (jordanZeroPart ha x) a = 0 := by
        rw [hB_symm.eq, hB_axis ha]
        exact axisProj_eq_zero_of_mem_eigenspace ha (by simp) zero_ne_one (jordanZeroPart_mem ha x)
      have hxη_a : B (jordanEtaPart ha x) a = 0 := by
        rw [hB_symm.eq, hB_axis ha]
        exact axisProj_eq_zero_of_mem_eigenspace ha (by simp) hη1 (jordanEtaPart_mem ha x)
      have hx0_yη : B (jordanZeroPart ha x) (jordanEtaPart ha y) = 0 :=
        hB_orth ha (jordanZeroPart_mem ha x) (jordanEtaPart_mem ha y)
      have hxη_y0 : B (jordanEtaPart ha x) (jordanZeroPart ha y) = 0 := by
        rw [hB_symm.eq]; exact hB_orth ha (jordanZeroPart_mem ha y) (jordanEtaPart_mem ha x)
      have ha_a : B a a = 1 := by rw [hB_axis ha, axisProj_self]
      rw [hmul_jordan ha x, hmul_jordan ha y]
      conv_lhs => rw [eq_axisProj_add_jordanParts ha y]
      conv_rhs => rw [eq_axisProj_add_jordanParts ha x]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        ha_a, ha_y0, ha_yη, hx0_a, hxη_a, hx0_yη, hxη_y0]; ring
  have hB_mul_all : ∀ u x y : A, B (u * x) y = B x (u * y) := fun u x y ↦
    Submodule.span_induction (p := fun w _ ↦ B (w * x) y = B x (w * y))
      (fun _ hw ↦ hB_mul_barX hw x y) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂])
      (fun r _ _ h ↦ by simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, h])
      (hspan_top Submodule.mem_top)
  exact ⟨B, isFrobeniusForm_iff.mpr ⟨hB_symm, fun u v w ↦ by rw [mul_comm u v, hB_mul_all v u w]⟩,
    hB_axis⟩

private lemma char_two_mul_and_axisProj_of_ne (h2 : (2 : K) = 0)
    {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a b : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a)
    (hb : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw b) (hne : a ≠ b) :
    a * b = 0 ∧ axisProj ha b = 0 := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  have hadd_self : ∀ u : A, u + u = 0 := fun u ↦ by rw [← two_smul K u, h2, zero_smul]
  have hsq_add : ∀ u v : A, (u + v) * (u + v) = u * u + v * v := fun u v ↦ by
    rw [add_mul, mul_add, mul_add, mul_comm v u, add_assoc (u * u),
      ← add_assoc (u * v), hadd_self (u * v), zero_add]
  set r := axisProj ha b; set b₀ := jordanZeroPart ha b; set bη := jordanEtaPart ha b
  have hb₀ := jordanZeroPart_mem ha b; have hbη := jordanEtaPart_mem ha b
  have hb_eq : b = r • a + b₀ + bη := eq_axisProj_add_jordanParts ha b
  have hb₀_sq : b₀ * b₀ ∈ eigenspace K a 0 := by
    simpa only [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton] using
      ha.mul_mem_eigenspaceSum (by simp) (by simp) hb₀ hb₀
  have hbη_sq : bη * bη ∈ eigenspace K a 1 ⊔ eigenspace K a 0 := by
    simpa only [jordanFusionLaw_star_eta_eta, eigenspaceSum_insert, eigenspaceSum_singleton] using
      ha.mul_mem_eigenspaceSum (by simp) (by simp) hbη hbη
  obtain ⟨u₁, hu₁, u₀, hu₀, hbη_sq_eq⟩ := Submodule.mem_sup.mp hbη_sq
  rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hu₁
  rcases hu₁ with ⟨r₁, rfl⟩
  have hb_sq_expand : (r * r + r₁) • a + (b₀ * b₀ + u₀) + 0 = r • a + b₀ + bη := by
    calc (r * r + r₁) • a + (b₀ * b₀ + u₀) + 0
        = (r • a) * (r • a) + b₀ * b₀ + (r₁ • a + u₀) := by
          rw [smul_mul_assoc, mul_smul_comm, ha.mul_self, smul_smul, add_smul, add_zero]; abel
      _ = (r • a + b₀ + bη) * (r • a + b₀ + bη) := by
          rw [hbη_sq_eq, hsq_add (r • a + b₀) bη, hsq_add (r • a) b₀]
      _ = r • a + b₀ + bη := hb_eq ▸ hb.mul_self
  have hbη0 : bη = 0 :=
    (jordan_decomp_unique ha (Submodule.add_mem _ hb₀_sq hu₀) hb₀
      (Submodule.zero_mem _) hbη hb_sq_expand).2.2.symm
  have hb_eq0 : b = r • a + b₀ := by rw [hb_eq, hbη0, add_zero]
  have hr_idemp : r * r = r := by
    have hb_sq0 : (r * r) • a + b₀ * b₀ + 0 = r • a + b₀ + 0 := by
      calc (r * r) • a + b₀ * b₀ + 0
          = (r • a) * (r • a) + b₀ * b₀ := by
            rw [smul_mul_assoc, mul_smul_comm, ha.mul_self, smul_smul, add_zero]
        _ = (r • a + b₀) * (r • a + b₀) := (hsq_add (r • a) b₀).symm
        _ = r • a + b₀ + 0 := by rw [← hb_eq0, hb.mul_self, add_zero]
    exact (jordan_decomp_unique ha hb₀_sq hb₀
      (Submodule.zero_mem _) (Submodule.zero_mem _) hb_sq0).1
  have hab : a * b = r • a := by
    have hab₀ : a * b₀ = 0 := by have h := (mem_eigenspace_iff K).mp hb₀; rwa [zero_smul] at h
    rw [hb_eq0, mul_add, mul_smul_comm, ha.mul_self, hab₀, add_zero]
  rcases (mul_eq_zero.mp (by linear_combination hr_idemp : r * (r - 1) = 0)).imp id sub_eq_zero.mp
    with hr0 | hr1
  · exact ⟨by rw [hab, hr0, zero_smul], hr0⟩
  · exfalso
    have ha_b1 : a ∈ eigenspace K b 1 := (mem_eigenspace_iff K).mpr (by rw [mul_comm, hab, hr1])
    rw [hb.eigenspace_one, Submodule.mem_span_singleton] at ha_b1
    rcases ha_b1 with ⟨c, hc⟩
    have hc_sq : (c * c - c) • b = 0 := by
      have hcb : (c * c) • b = c • b := by
        calc (c * c) • b = (c • b) * (c • b) := by
              rw [smul_mul_assoc, mul_smul_comm, hb.mul_self, smul_smul]
          _ = c • b := by rw [hc, ha.mul_self]
      rw [sub_smul, hcb, sub_self]
    have hcc : c * (c - 1) = 0 := by
      linear_combination (smul_eq_zero.mp hc_sq).resolve_right hb.ne_zero
    have hc1 : c = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp hcc).resolve_left
      fun hc0 ↦ ha.ne_zero (by rw [← hc, hc0, zero_smul])
    rw [hc1, one_smul] at hc; exact hne hc.symm

private lemma exists_frobeniusForm_char_two (h2 : (2 : K) = 0)
    {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X) :
    ∃ B : LinearMap.BilinForm K A, IsFrobeniusForm B ∧
      ∀ {d : A} (hd : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw d) (y : A),
        B d y = axisProj hd y := by
  classical
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  set F := (jordanFusionLaw η hη0 hη1).toFusionLaw
  have hproj_symm : ∀ {u v : A} (hu : IsPrimitiveAxis F u) (hv : IsPrimitiveAxis F v),
      axisProj hu v = axisProj hv u := fun {u v} hu hv ↦ by
    by_cases huv : u = v
    · subst huv; simp only [axisProj_self]
    · rw [(char_two_mul_and_axisProj_of_ne h2 hu hv huv).2,
        (char_two_mul_and_axisProj_of_ne h2 hv hu (Ne.symm huv)).2]
  have hspan_top : ⊤ ≤ Submodule.span K (Set.range ((↑) : X → A)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact span_ge_top_of_mul_mem hAX subset_rfl fun {a b} haX hbX ↦ by
      by_cases hab : a = b
      · subst hab; rw [(hAX.isPrimitiveAxis haX).mul_self]; exact Submodule.subset_span haX
      · rw [(char_two_mul_and_axisProj_of_ne h2 (hAX.isPrimitiveAxis haX)
          (hAX.isPrimitiveAxis hbX) hab).1]
        exact Submodule.zero_mem _
  have hli : LinearIndependent K ((↑) : X → A) := by
    rw [linearIndependent_iff']
    intro s g hsum j hj
    have hj_ax := hAX.isPrimitiveAxis j.property
    have h0 : axisProj hj_ax (∑ i ∈ s, g i • (i : A)) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at h0
    have hterm : ∀ i ∈ s, axisProj hj_ax (g i • (i : A)) = if i = j then g i else 0 :=
      fun i _ ↦ by
        rw [map_smul, smul_eq_mul]
        split_ifs with hij
        · subst hij; rw [axisProj_self, mul_one]
        · rw [(char_two_mul_and_axisProj_of_ne h2 hj_ax (hAX.isPrimitiveAxis i.property)
            (Subtype.coe_ne_coe.mpr (Ne.symm hij))).2, mul_zero]
    simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', hj, ↓reduceIte] at h0
    exact h0
  let e : Module.Basis X K A := Module.Basis.mk hli hspan_top
  have he : ∀ i : X, IsPrimitiveAxis F (e i) :=
    fun i ↦ by rw [Module.Basis.mk_apply]; exact hAX.isPrimitiveAxis i.property
  set B : LinearMap.BilinForm K A := e.constr K (fun i ↦ axisProj (he i))
  have hB_symm : B.IsSymm := (LinearMap.BilinForm.isSymm_iff_basis e).mpr fun i j ↦ by
    simp only [B, Module.Basis.constr_basis]; exact hproj_symm (he i) (he j)
  have hB_axis : ∀ {d : A} (hd : IsPrimitiveAxis F d) (y : A), B d y = axisProj hd y :=
    fun {d} hd y ↦ by
      have hφ : B d = axisProj hd := e.ext fun i ↦ by
        rw [hB_symm.eq d (e i)]; simp only [B, Module.Basis.constr_basis]
        exact hproj_symm (he i) hd
      exact LinearMap.congr_fun hφ y
  have hB_basis_mul : ∀ i j k : X, B (e i * e j) (e k) = B (e i) (e j * e k) := fun i j k ↦ by
    have hne_ei : ∀ {u v : X}, u ≠ v → e u ≠ e v :=
      fun huv ↦ by simp only [e, Module.Basis.mk_apply]; exact Subtype.coe_ne_coe.mpr huv
    by_cases hij : i = j
    · subst hij; rw [(he i).mul_self]
      by_cases hik : i = k
      · subst hik; rw [(he i).mul_self]
      · rw [(char_two_mul_and_axisProj_of_ne h2 (he i) (he k) (hne_ei hik)).1, map_zero,
          hB_axis (he i), (char_two_mul_and_axisProj_of_ne h2 (he i) (he k) (hne_ei hik)).2]
    · rw [(char_two_mul_and_axisProj_of_ne h2 (he i) (he j) (hne_ei hij)).1,
        map_zero, LinearMap.zero_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [(he j).mul_self, hB_axis (he i),
          (char_two_mul_and_axisProj_of_ne h2 (he i) (he j) (hne_ei hij)).2]
      · rw [(char_two_mul_and_axisProj_of_ne h2 (he j) (he k) (hne_ei hjk)).1, map_zero]
  have hB_assoc : ∀ x y z : A, B (x * y) z = B x (y * z) := fun x y z ↦ by
    let L₁ : A →ₗ[K] K := (B.flip z).comp (LinearMap.mulRight K y)
    let R₁ : A →ₗ[K] K := B.flip (y * z)
    have h₁ : L₁ = R₁ := e.ext fun i ↦ by
      change B (e i * y) z = B (e i) (y * z)
      let L₂ : A →ₗ[K] K := (B.flip z).comp (LinearMap.mulLeft K (e i))
      let R₂ : A →ₗ[K] K := (B (e i)).comp (LinearMap.mulRight K z)
      have h₂ : L₂ = R₂ := e.ext fun j ↦ by
        change B (e i * e j) z = B (e i) (e j * z)
        let L₃ : A →ₗ[K] K := B (e i * e j)
        let R₃ : A →ₗ[K] K := (B (e i)).comp (LinearMap.mulLeft K (e j))
        have h₃ : L₃ = R₃ := e.ext fun k ↦ hB_basis_mul i j k
        exact LinearMap.congr_fun h₃ z
      exact LinearMap.congr_fun h₂ y
    exact LinearMap.congr_fun h₁ x
  exact ⟨B, isFrobeniusForm_iff.mpr ⟨hB_symm, hB_assoc⟩, hB_axis⟩

private lemma exists_frobeniusForm_with_axis_apply {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1}
    {X : Set A} (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X) :
    ∃ B : LinearMap.BilinForm K A, IsFrobeniusForm B ∧
      ∀ {d : A} (hd : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw d) (y : A),
        B d y = axisProj hd y := by
  by_cases h2 : (2 : K) = 0
  · exact exists_frobeniusForm_char_two h2 hAX
  · exact exists_frobeniusForm_char_ne_two h2 hAX

/-- Hall--Segev--Shpectorov theorem (arbitrary field characteristic): every primitive axial algebra
of Jordan type $\mathcal{J}(\eta)$ ($\eta \notin \{0, 1\}$) generated by `X` admits a unique
Frobenius form `B` satisfying $B(a, a) = 1$ for all $a \in X$. -/
theorem existsUnique_frobeniusForm_jordanFusionLaw {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1}
    {X : Set A} (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X) :
    ∃! B : LinearMap.BilinForm K A, IsFrobeniusForm B ∧ ∀ a ∈ X, B a a = 1 := by
  obtain ⟨B, hB, haxis⟩ := exists_frobeniusForm_with_axis_apply hAX
  have hnorm : ∀ a ∈ X, B a a = 1 := fun a haX ↦ by
    rw [haxis (hAX.isPrimitiveAxis haX) a, axisProj_self]
  exact ⟨B, ⟨hB, hnorm⟩, fun B' ⟨hB', hnorm'⟩ ↦
    frobeniusForm_unique_of_isPrimitiveAxialAlgebra hAX hB' hB fun a haX ↦
      (hnorm' a haX).trans (hnorm a haX).symm⟩

/-- The canonical normalized Frobenius form on a primitive $\mathcal{J}(\eta)$-axial algebra
generated by `X`, uniquely determined by $(a, a) = 1$ for all $a \in X$. -/
noncomputable def jordanFrobeniusForm {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X) :
    LinearMap.BilinForm K A :=
  (existsUnique_frobeniusForm_jordanFusionLaw hAX).choose

/-- Definitional unfolding of `AxialAlgebra.jordanFrobeniusForm`. -/
theorem jordanFrobeniusForm_def {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X) :
    jordanFrobeniusForm hAX = (existsUnique_frobeniusForm_jordanFusionLaw hAX).choose := by rfl

/-- `AxialAlgebra.jordanFrobeniusForm hAX` is a Frobenius form on `A`. -/
theorem isFrobeniusForm_jordanFrobeniusForm {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X) :
    IsFrobeniusForm (jordanFrobeniusForm hAX) :=
  (existsUnique_frobeniusForm_jordanFusionLaw hAX).choose_spec.1.1

/-- Every generating axis `a ∈ X` has norm `1` under `AxialAlgebra.jordanFrobeniusForm hAX`. -/
theorem jordanFrobeniusForm_self_eq_one_of_mem {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X)
    {a : A} (ha : a ∈ X) :
    jordanFrobeniusForm hAX a a = 1 :=
  (existsUnique_frobeniusForm_jordanFusionLaw hAX).choose_spec.1.2 a ha

/-- Uniqueness of `AxialAlgebra.jordanFrobeniusForm`: any Frobenius form normalizing every `a ∈ X`
to `1` equals `jordanFrobeniusForm hAX`. -/
theorem jordanFrobeniusForm_unique {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X)
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) (hnorm : ∀ a ∈ X, B a a = 1) :
    B = jordanFrobeniusForm hAX :=
  (existsUnique_frobeniusForm_jordanFusionLaw hAX).choose_spec.2 B ⟨hB, hnorm⟩

/-- Pairing with any primitive $\mathcal{J}(\eta)$-axis `d : A` (not necessarily in `X`) under
`jordanFrobeniusForm hAX` coincides with the axis projection functional `axisProj hd`. -/
theorem jordanFrobeniusForm_axis_apply {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X)
    {d : A} (hd : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw d) (y : A) :
    jordanFrobeniusForm hAX d y = axisProj hd y := by
  obtain ⟨B, hB, haxis⟩ := exists_frobeniusForm_with_axis_apply hAX
  have hBeq : B = jordanFrobeniusForm hAX := jordanFrobeniusForm_unique hAX hB fun a haX ↦ by
    rw [haxis (hAX.isPrimitiveAxis haX) a, axisProj_self]
  rw [← hBeq, haxis hd y]

/-- Every primitive $\mathcal{J}(\eta)$-axis `d : A` (not necessarily in `X`) satisfies
$(d, d) = 1$ under `jordanFrobeniusForm hAX`. -/
theorem jordanFrobeniusForm_self_eq_one {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw X)
    {d : A} (hd : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw d) :
    jordanFrobeniusForm hAX d d = 1 := by
  rw [jordanFrobeniusForm_axis_apply hAX hd d, axisProj_self]
end HallSegevShpectorov

/-! ### 4. Concrete Matsuo and product-algebra benchmarks -/
section Benchmarks
namespace Matsuo3C
variable {K : Type*} [Field K] [NeZero (2 : K)] {η : K}
/-- The three-dimensional Matsuo / Norton--Sakuma algebra `Matsuo3C K η` is a primitive
$\mathcal{J}(\eta)$-axial algebra generated by `{a0, a1, a2}`. -/
theorem isPrimitiveAxialAlgebra (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw
      ({a0, a1, a2} : Set (Matsuo3C K η)) := by
  refine isPrimitiveAxialAlgebra_iff.mpr ⟨?_, NonUnitalAlgebra.eq_top_iff.mpr fun x ↦ ?_⟩
  · rintro a (rfl | rfl | rfl)
    · exact isPrimitiveAxis_a0 hη0 hη1
    · exact isPrimitiveAxis_a1 hη0 hη1
    · exact isPrimitiveAxis_a2 hη0 hη1
  · have hx : x = x.c0 • a0 + x.c1 • a1 + x.c2 • a2 := by ext <;> simp
    rw [hx]
    exact add_mem (add_mem
      (SMulMemClass.smul_mem x.c0 (NonUnitalAlgebra.subset_adjoin K (by simp)))
      (SMulMemClass.smul_mem x.c1 (NonUnitalAlgebra.subset_adjoin K (by simp))))
      (SMulMemClass.smul_mem x.c2 (NonUnitalAlgebra.subset_adjoin K (by simp)))

/-- On `Matsuo3C K η`, the Hall--Segev--Shpectorov canonical Frobenius form coincides with the
explicit Norton--Sakuma bilinear form `Matsuo3C.frobeniusForm`. -/
@[simp, grind =] theorem jordanFrobeniusForm_eq_frobeniusForm (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    jordanFrobeniusForm (isPrimitiveAxialAlgebra (K := K) hη0 hη1) = frobeniusForm :=
  (jordanFrobeniusForm_unique (isPrimitiveAxialAlgebra (K := K) hη0 hη1)
    isFrobeniusForm_frobeniusForm (by rintro a (rfl | rfl | rfl) <;> simp)).symm
end Matsuo3C

/-- Separation witness between `IsAxis` and `IsPrimitiveAxis`: in $K \times K$, $(1, 1)$ is a
$\mathcal{J}(\eta)$-axis (`IsAxis`) even though it is not primitive
(`not_isPrimitiveAxis_prod_one`). -/
theorem isAxis_prod_one {K : Type*} [Field K] {η : K} (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsAxis (jordanFusionLaw η hη0 hη1).toFusionLaw ((1, 1) : K × K) := by
  have he1 : eigenspace K ((1, 1) : K × K) 1 = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x₁, x₂⟩ _; rw [mem_eigenspace_iff]; ext <;> simp
  have he_ne1 : ∀ {μ : K}, μ ≠ 1 → eigenspace K ((1, 1) : K × K) μ = ⊥ := fun {μ} hμ ↦ by
    rw [eq_bot_iff]; rintro ⟨x₁, x₂⟩ hx; rw [mem_eigenspace_iff] at hx
    have hsub : ((1 - μ) : K) • ((x₁, x₂) : K × K) = 0 := by
      rw [sub_smul, one_smul]; ext
      · exact sub_eq_zero.mpr (by simpa using congrArg Prod.fst hx)
      · exact sub_eq_zero.mpr (by simpa using congrArg Prod.snd hx)
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμ.symm)
  refine isAxis_iff.mpr
    ⟨by simp, fun h ↦ one_ne_zero (congrArg Prod.fst h), by ext <;> simp, ?_, ?_⟩
  · rw [eq_top_iff]; intro x _
    exact mem_eigenspaceSum_of_mem K (μ := 1) (by simp) (he1 ▸ Submodule.mem_top)
  · intro μ hμ ν hν x hx y hy
    simp only [jordanFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
    rcases hμ with rfl | rfl | rfl
    · rcases hν with rfl | rfl | rfl
      · rw [jordanFusionLaw_star_one_one, eigenspaceSum_singleton, he1]; exact Submodule.mem_top
      · rw [he_ne1 zero_ne_one, Submodule.mem_bot] at hy; subst hy; simp
      · rw [he_ne1 hη1, Submodule.mem_bot] at hy; subst hy; simp
    · rw [he_ne1 zero_ne_one, Submodule.mem_bot] at hx; subst hx; simp
    · rw [he_ne1 hη1, Submodule.mem_bot] at hx; subst hx; simp

/-- Arbitrary-characteristic benchmark (including $\mathrm{char}\, K = 2$, e.g. $\mathbb{F}_4$):
$K \times K$ is a primitive $\mathcal{J}(\eta)$-axial algebra generated by $\{(1, 0), (0, 1)\}$. -/
theorem isPrimitiveAxialAlgebra_prod {K : Type*} [Field K] {η : K}
    (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    IsPrimitiveAxialAlgebra K (jordanFusionLaw η hη0 hη1).toFusionLaw
      ({(1, 0), (0, 1)} : Set (K × K)) := by
  have h10 : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw ((1, 0) : K × K) := by
    have he1 : eigenspace K ((1, 0) : K × K) 1 = K ∙ ((1, 0) : K × K) := by
      ext ⟨x₁, x₂⟩; rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
      refine ⟨fun hx ↦ ⟨x₁, Prod.ext (by simp) (by simpa using congrArg Prod.snd hx)⟩, ?_⟩
      rintro ⟨r, hr⟩; rw [← hr]; ext <;> simp
    have he0 : eigenspace K ((1, 0) : K × K) 0 = K ∙ ((0, 1) : K × K) := by
      ext ⟨x₁, x₂⟩; rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
      refine ⟨fun hx ↦ ⟨x₂, Prod.ext (by simpa using (congrArg Prod.fst hx).symm) (by simp)⟩, ?_⟩
      rintro ⟨r, hr⟩; rw [← hr]; ext <;> simp
    have heη : eigenspace K ((1, 0) : K × K) η = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨x₁, x₂⟩ hx; rw [mem_eigenspace_iff] at hx
      have h1 : x₁ = η * x₁ := by simpa using congrArg Prod.fst hx
      have h2 : 0 = η * x₂ := by simpa using congrArg Prod.snd hx
      have hx1 : x₁ = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 : (1 - η) * x₁ = 0)).resolve_left
          (sub_ne_zero.mpr hη1.symm)
      exact Prod.ext hx1 ((mul_eq_zero.mp h2.symm).resolve_left hη0)
    refine isPrimitiveAxis_iff.mpr ⟨by simp, fun h ↦ one_ne_zero (congrArg Prod.fst h),
      by ext <;> simp, he1, ?_, ?_⟩
    · rw [eq_top_iff]; rintro ⟨x₁, x₂⟩ _
      have hx_eq : ((x₁, x₂) : K × K) = x₁ • (1, 0) + x₂ • (0, 1) := by ext <;> simp
      rw [hx_eq]
      exact Submodule.add_mem _
        (mem_eigenspaceSum_of_mem K (μ := 1) (by simp)
          (he1 ▸ Submodule.mem_span_singleton.mpr ⟨x₁, rfl⟩))
        (mem_eigenspaceSum_of_mem K (μ := 0) (by simp)
          (he0 ▸ Submodule.mem_span_singleton.mpr ⟨x₂, rfl⟩))
    · intro μ hμ ν hν x hx y hy
      simp only [jordanFusionLaw_carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ hν
      rcases hμ with rfl | rfl | rfl
      · rcases hν with rfl | rfl | rfl
        · rw [he1, Submodule.mem_span_singleton] at hx hy
          rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
          rw [jordanFusionLaw_star_one_one, eigenspaceSum_singleton, he1,
            Submodule.mem_span_singleton]
          exact ⟨r * s, by ext <;> simp⟩
        · rw [he1, Submodule.mem_span_singleton] at hx; rw [he0, Submodule.mem_span_singleton] at hy
          rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
          rw [jordanFusionLaw_star_one_zero, eigenspaceSum_empty, Submodule.mem_bot]; ext <;> simp
        · rw [heη, Submodule.mem_bot] at hy; subst hy; simp
      · rcases hν with rfl | rfl | rfl
        · rw [he0, Submodule.mem_span_singleton] at hx; rw [he1, Submodule.mem_span_singleton] at hy
          rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
          rw [jordanFusionLaw_star_zero_one, eigenspaceSum_empty, Submodule.mem_bot]; ext <;> simp
        · rw [he0, Submodule.mem_span_singleton] at hx hy
          rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
          rw [jordanFusionLaw_star_zero_zero, eigenspaceSum_singleton, he0,
            Submodule.mem_span_singleton]
          exact ⟨r * s, by ext <;> simp⟩
        · rw [heη, Submodule.mem_bot] at hy; subst hy; simp
      · rw [heη, Submodule.mem_bot] at hx; subst hx; simp
  have h01 : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw ((0, 1) : K × K) :=
    h10.map_equiv (LinearEquiv.prodComm K K K) (fun _ _ ↦ rfl)
  refine isPrimitiveAxialAlgebra_iff.mpr ⟨?_, NonUnitalAlgebra.eq_top_iff.mpr fun ⟨x₁, x₂⟩ ↦ ?_⟩
  · rintro a (rfl | rfl)
    · exact h10
    · exact h01
  · have hx : ((x₁, x₂) : K × K) = x₁ • (1, 0) + x₂ • (0, 1) := by ext <;> simp
    rw [hx]
    exact add_mem
      (SMulMemClass.smul_mem x₁ (NonUnitalAlgebra.subset_adjoin K (by simp)))
      (SMulMemClass.smul_mem x₂ (NonUnitalAlgebra.subset_adjoin K (by simp)))
end Benchmarks

end AxialAlgebra
