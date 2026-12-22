module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Ring

/-!
# Baric Algebras, Weight Homomorphisms, and Semi-Natural Bases

This module develops the foundational definitions and classical characterizations of baric algebras
over a field $K$ (not assumed associative or unital), following Etherington (1939) and Schafer
(1949).

## Main declarations

* `NonAssocRing.IsBaric`: predicate asserting that a non-associative, non-unital algebra $A$ over a
  field $K$ admits a nonzero $K$-algebra homomorphism $\omega: A \toₙₐ[K] K$.
* `NonAssocRing.weightHomSet`: the set of all weight homomorphisms $\omega: A \toₙₐ[K] K$ with
  $\omega \ne 0$.
* `Module.Basis.structureConstants`: the structure constants
  $\gamma_{ijk} = b.\mathrm{repr}(b_i b_j)_k$ of an algebra with respect to a basis $b$.
* `Module.Basis.IsSemiNatural`: predicate asserting that $\sum_k \gamma_{ijk} = 1$ for all $i, j$.
* `Module.Basis.etheringtonSolutions`: the set of nontrivial solutions $x \ne 0$ to Etherington's
  system $x_i x_j = \sum_k \gamma_{ijk} x_k$.
* `Module.Basis.weightHomEquivEtherington`: Etherington's bijection between weight homomorphisms
  of $A$ and nontrivial solutions of Etherington's system in a finite basis.
* `NonAssocRing.isBaric_iff_exists_isSemiNatural`: Schafer's theorem that an algebra admitting a
  nonempty finite basis over a field is baric if and only if it admits a semi-natural basis.

## Source correspondence

* I. M. H. Etherington, *Genetic algebras*, Proc. Roy. Soc. Edinburgh 59 (1939), 242–258;
  R. D. Schafer, *Structure of genetic algebras*, Amer. J. Math. 71 (1949), 121–135:
  - -> `NonAssocRing.IsBaric`, `NonAssocRing.isBaric_iff`,
    `NonAssocRing.weightHomSet`, `NonAssocRing.mem_weightHomSet`,
    `NonAssocRing.isBaric_iff_nonempty_weightHomSet`
  - -> `Module.Basis.structureConstants`,
    `Module.Basis.structureConstants_apply`, `Module.Basis.mul_eq_sum_structureConstants`,
    `Module.Basis.IsSemiNatural`, `Module.Basis.isSemiNatural_iff`,
    `Module.Basis.etheringtonSolutions`, `Module.Basis.mem_etheringtonSolutions`
  - -> `Module.Basis.weightHomEquivEtherington`,
    `Module.Basis.weightHomEquivEtherington_apply`
  - ->
    `NonAssocRing.isBaric_iff_exists_isSemiNatural`

## References

* Dali Zangurashvili, *The criteria for the uniqueness of a weight homomorphism of a baric
  algebra*, arXiv:2412.04612 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NonAssocRing

section Baric

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A (not necessarily associative or unital) algebra `A` over a field `K` is *baric* if it
admits a nonzero `K`-algebra homomorphism `ω : A →ₙₐ[K] K` (a *weight homomorphism*). -/
def IsBaric : Prop :=
  ∃ ω : A →ₙₐ[K] K, ω ≠ 0

lemma isBaric_iff : IsBaric K A ↔ ∃ ω : A →ₙₐ[K] K, ω ≠ 0 :=
  Iff.rfl

/-- The set of all weight homomorphisms (nonzero `K`-algebra homomorphisms `A →ₙₐ[K] K`). -/
def weightHomSet : Set (A →ₙₐ[K] K) :=
  {ω | ω ≠ 0}

@[simp]
lemma mem_weightHomSet {ω : A →ₙₐ[K] K} : ω ∈ weightHomSet K A ↔ ω ≠ 0 :=
  Iff.rfl

lemma isBaric_iff_nonempty_weightHomSet : IsBaric K A ↔ (weightHomSet K A).Nonempty :=
  Iff.rfl

end Baric

end NonAssocRing

namespace Module.Basis

section StructureConstants

variable {ι R A : Type*} [Fintype ι] [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The structure constants `γ i j k = b.repr (b i * b j) k` of an algebra `A` with respect to a
finite basis `b : Module.Basis ι R A`. -/
@[expose] noncomputable def structureConstants (b : Module.Basis ι R A) (i j k : ι) : R :=
  b.repr (b i * b j) k

omit [Fintype ι] in
@[simp]
lemma structureConstants_apply (b : Module.Basis ι R A) (i j k : ι) :
    b.structureConstants i j k = b.repr (b i * b j) k :=
  rfl

lemma mul_eq_sum_structureConstants (b : Module.Basis ι R A) (i j : ι) :
    b i * b j = ∑ k : ι, b.structureConstants i j k • b k := by
  conv_lhs => rw [← b.sum_repr (b i * b j)]
  rfl

/-- A finite basis `b` of an `R`-algebra `A` is *semi-natural* if the structure constants satisfy
`∑ k, γ i j k = 1` for all `i, j`. -/
def IsSemiNatural (b : Module.Basis ι R A) : Prop :=
  ∀ i j : ι, ∑ k : ι, b.structureConstants i j k = 1

lemma isSemiNatural_iff (b : Module.Basis ι R A) :
    b.IsSemiNatural ↔ ∀ i j : ι, ∑ k : ι, b.structureConstants i j k = 1 :=
  Iff.rfl

/-- The set of nontrivial solutions `x ≠ 0` in `ι → R` to Etherington's system of equations
`x i * x j = ∑ k, γ i j k * x k`. -/
def etheringtonSolutions (b : Module.Basis ι R A) : Set (ι → R) :=
  {x | x ≠ 0 ∧ ∀ i j : ι, x i * x j = ∑ k : ι, b.structureConstants i j k * x k}

@[simp]
lemma mem_etheringtonSolutions {b : Module.Basis ι R A} {x : ι → R} :
    x ∈ b.etheringtonSolutions ↔
      x ≠ 0 ∧ ∀ i j : ι, x i * x j = ∑ k : ι, b.structureConstants i j k * x k :=
  Iff.rfl

end StructureConstants

section Etherington

variable {ι K A : Type*} [Fintype ι] [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]

private noncomputable def weightHomOfEtherington (b : Module.Basis ι K A) (x : ι → K)
    (hx : ∀ i j : ι, x i * x j = ∑ k : ι, b.structureConstants i j k * x k) :
    A →ₙₐ[K] K where
  toFun a := ∑ i : ι, b.repr a i * x i
  map_zero' := by simp
  map_add' a c := by
    simp only [map_add, add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [map_smul, smul_apply, smul_eq_mul, MonoidHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  map_mul' a c := by
    have ha : a = ∑ i : ι, b.repr a i • b i := (b.sum_repr a).symm
    have hc : c = ∑ j : ι, b.repr c j • b j := (b.sum_repr c).symm
    have hmul : a * c = ∑ i : ι, ∑ j : ι, (b.repr a i * b.repr c j) • (b i * b j) := by
      conv_lhs => rw [ha, hc]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum, smul_mul_smul_comm]
    have hrepr : ∀ k : ι,
        b.repr (a * c) k =
          ∑ i : ι, ∑ j : ι, (b.repr a i * b.repr c j) * b.structureConstants i j k := by
      intro k
      simp [hmul, map_sum, structureConstants]
    calc
      ∑ k : ι, b.repr (a * c) k * x k
          = ∑ k : ι,
              (∑ i : ι, ∑ j : ι, (b.repr a i * b.repr c j) * b.structureConstants i j k) * x k := by
            refine Finset.sum_congr rfl fun k _ => by rw [hrepr k]
      _ = ∑ i : ι, ∑ j : ι,
            (b.repr a i * b.repr c j) * (∑ k : ι, b.structureConstants i j k * x k) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : ι, ∑ j : ι, (b.repr a i * b.repr c j) * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by rw [← hx i j]
      _ = (∑ i : ι, b.repr a i * x i) * (∑ j : ι, b.repr c j * x j) := by
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring

private lemma weightHomOfEtherington_apply_basis (b : Module.Basis ι K A) (x : ι → K)
    (hx : ∀ i j : ι, x i * x j = ∑ k : ι, b.structureConstants i j k * x k) (i : ι) :
    weightHomOfEtherington b x hx (b i) = x i := by
  classical
  simp [weightHomOfEtherington, Module.Basis.repr_self, Finsupp.single_apply]

/-- Etherington's canonical bijection between weight homomorphisms of `A` and nontrivial
solutions of Etherington's system with respect to a finite basis `b`. -/
noncomputable def weightHomEquivEtherington (b : Module.Basis ι K A) :
    NonAssocRing.weightHomSet K A ≃ b.etheringtonSolutions where
  toFun ω :=
    ⟨fun i => ω.val (b i), by
      refine ⟨?_, ?_⟩
      · intro hzero
        apply ω.property
        ext a
        rw [← b.sum_repr a, map_sum, NonUnitalAlgHom.zero_apply]
        apply Finset.sum_eq_zero
        intro i _
        have hi0 : ω.val (b i) = 0 := congrFun hzero i
        rw [map_smul, hi0, smul_zero]
      · intro i j
        have hmul : ω.val (b i * b j) = ω.val (b i) * ω.val (b j) := map_mul ω.val (b i) (b j)
        rw [← hmul]
        conv_lhs => rw [b.mul_eq_sum_structureConstants i j]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp⟩
  invFun x :=
    ⟨weightHomOfEtherington b x.val x.property.2, by
      intro hzero
      apply x.property.1
      ext i
      have h1 := congrFun (congrArg DFunLike.coe hzero) (b i)
      simpa [weightHomOfEtherington_apply_basis] using h1⟩
  left_inv ω := by
    ext a
    conv_rhs => rw [← b.sum_repr a]
    simp only [weightHomOfEtherington, NonUnitalAlgHom.coe_mk, map_sum, map_smul, smul_eq_mul]
  right_inv x := by
    ext i
    simp [weightHomOfEtherington_apply_basis]

@[simp]
lemma weightHomEquivEtherington_apply (b : Module.Basis ι K A)
    (ω : NonAssocRing.weightHomSet K A) (i : ι) :
    (b.weightHomEquivEtherington ω).val i = ω.val (b i) := by
  simp [weightHomEquivEtherington]

end Etherington

end Module.Basis

namespace NonAssocRing

section Schafer

variable {ι K A : Type*} [Fintype ι] [Nonempty ι] [Field K]
  [NonUnitalNonAssocRing A] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]

/-- Schafer's theorem: an algebra `A` over a field `K` admitting a nonempty finite basis
`b₀ : Module.Basis ι K A` is baric if and only if it admits a semi-natural basis. -/
theorem isBaric_iff_exists_isSemiNatural (b₀ : Module.Basis ι K A) :
    IsBaric K A ↔ ∃ b : Module.Basis ι K A, b.IsSemiNatural := by
  classical
  constructor
  · rintro ⟨ω, hω⟩
    have hex : ∃ i₀ : ι, ω (b₀ i₀) ≠ 0 := by
      by_contra h
      push Not at h
      apply hω
      ext a
      rw [← b₀.sum_repr a, map_sum, NonUnitalAlgHom.zero_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, h i, smul_zero]
    obtain ⟨i₀, hi₀⟩ := hex
    let u : A := (ω (b₀ i₀))⁻¹ • b₀ i₀
    have hu : ω u = 1 := by
      simp [u, map_smul, smul_eq_mul, inv_mul_cancel₀ hi₀]
    let v : ι → A := fun i => if i = i₀ then u else b₀ i + (1 - ω (b₀ i)) • u
    have hv_weight : ∀ i : ι, ω (v i) = 1 := by
      intro i
      dsimp only [v]
      split_ifs with hi
      · exact hu
      · simp [map_add, map_smul, smul_eq_mul, hu]
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hci : ∀ i : ι, i ≠ i₀ → c i = 0 := by
        intro i hi
        have hrepr := congrArg (fun a => b₀.repr a i) hc
        simp only [map_zero, map_sum, zero_apply] at hrepr
        have hterm : ∀ j : ι, b₀.repr (c j • v j) i = if j = i then c i else 0 := by
          intro j
          rw [map_smul, smul_apply, smul_eq_mul]
          dsimp only [v]
          by_cases hj₀ : j = i₀
          · subst j
            simp [u, map_smul, Module.Basis.repr_self, hi, Ne.symm hi]
          · by_cases hji : j = i
            · subst j
              simp [hj₀, map_add, map_smul, u, Module.Basis.repr_self]
            · simp [hj₀, hji, map_add, map_smul, u, Module.Basis.repr_self, hi]
        have hsum : (∑ j : ι, b₀.repr (c j • v j)) i = ∑ j : ι, b₀.repr (c j • v j) i := by
          induction (Finset.univ : Finset ι) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha]
        rw [hsum] at hrepr
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
        exact hrepr
      have hci₀ : c i₀ = 0 := by
        rw [Finset.sum_eq_single i₀] at hc
        · simp only [v, ↓reduceIte] at hc
          have hω := congrArg ω hc
          rw [map_zero, map_smul, smul_eq_mul, hu, mul_one] at hω
          exact hω
        · intro j _ hj
          rw [hci j hj, zero_smul]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      intro i
      by_cases hi : i = i₀
      · rw [hi]; exact hci₀
      · exact hci i hi
    have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
      rw [← b₀.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · rw [hi]
        have hmem : v i₀ ∈ Submodule.span K (Set.range v) :=
          Submodule.subset_span ⟨i₀, rfl⟩
        have heq : b₀ i₀ = ω (b₀ i₀) • v i₀ := by
          simp [v, u, smul_smul, mul_inv_cancel₀ hi₀]
        rw [heq]
        exact Submodule.smul_mem _ _ hmem
      · have hvi : v i ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
        have hvi₀ : v i₀ ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨i₀, rfl⟩
        have heq : b₀ i = v i - (1 - ω (b₀ i)) • v i₀ := by
          simp [v, hi]
        rw [heq]
        exact Submodule.sub_mem _ hvi (Submodule.smul_mem _ _ hvi₀)
    let b : Module.Basis ι K A := Module.Basis.mk hv_li hv_span
    refine ⟨b, ?_⟩
    intro i j
    have hb_eq : ∀ k : ι, b k = v k := fun k => Module.Basis.mk_apply hv_li hv_span k
    have hmul : ω (b i * b j) = 1 := by
      rw [map_mul, hb_eq i, hb_eq j, hv_weight i, hv_weight j, mul_one]
    rw [b.mul_eq_sum_structureConstants i j, map_sum] at hmul
    calc
      ∑ k : ι, b.structureConstants i j k
          = ∑ k : ι, b.structureConstants i j k * ω (b k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hb_eq k, hv_weight k, mul_one]
      _ = ∑ k : ι, ω (b.structureConstants i j k • b k) := by
            refine Finset.sum_congr rfl fun k _ => by simp [map_smul]
      _ = 1 := hmul
  · rintro ⟨b, hb⟩
    have hsol : (fun _ : ι => (1 : K)) ∈ b.etheringtonSolutions := by
      refine ⟨?_, ?_⟩
      · intro hzero
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact one_ne_zero (congrFun hzero i₀)
      · intro i j
        simp only [mul_one]
        exact (hb i j).symm
    let ω := b.weightHomEquivEtherington.symm ⟨fun _ => 1, hsol⟩
    exact ⟨ω.val, ω.property⟩

end Schafer

end NonAssocRing
