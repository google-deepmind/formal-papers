module

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Basic
public import PaperLib.Algebra.NonAssociative.JacobiJordan.Cohomology
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Symplectic Jacobi–Jordan Algebras and Engel's Theorem

This module develops Engel's theorem and the foundational theory of symplectic Jacobi–Jordan
algebras over fields and commutative rings (Burde–Fialowski 2014; Baklouti–Benayadi 2021):

1. **Engel's theorem and annihilator nonvanishing**: every representation of a finite-dimensional
   Jacobi–Jordan algebra over a field of characteristic not `2` or `3` on a nontrivial vector
   space admits a nonzero annihilated vector (`JacobiJordan.exists_ne_zero_annihilated_of_isRep`),
   so every nontrivial finite-dimensional Jacobi–Jordan algebra has a nonzero annihilator element
   (`JacobiJordan.exists_ne_zero_mem_annihilator`).
2. **Symplectic Jacobi–Jordan algebras and associated right-skew-symmetric product**:
   `JacobiJordan.IsSymplectic`, `JacobiJordan.SymplecticEquiv`, and the right-skew-symmetric
   product `JacobiJordan.symplecticProduct` satisfying `ω (symplecticProduct ω hnd x y) z =
   ω x (y * z)` and `symplecticProduct ω hnd x y + symplecticProduct ω hnd y x = x * y`.

## Main declarations

- `JacobiJordan.annihilatorSubmodule`, `JacobiJordan.annihilatorSubmodule_def`,
  `JacobiJordan.mem_annihilatorSubmodule_iff`
- `JacobiJordan.exists_ne_zero_annihilated_of_isRep`,
  `JacobiJordan.exists_ne_zero_mem_annihilator`
- `JacobiJordan.IsSymplectic`, `JacobiJordan.isSymplectic_def`, `JacobiJordan.isSymplectic_iff`,
  `JacobiJordan.IsSymplectic.even_finrank`
- `JacobiJordan.SymplecticEquiv`, `JacobiJordan.SymplecticEquiv.isSymplectic_iff`
- `JacobiJordan.symplecticProduct`, `JacobiJordan.apply_symplecticProduct`,
  `JacobiJordan.symplecticProduct_add_swap`, `JacobiJordan.symplecticProduct_right_skew`

## References

* S. El bourkadi, M. W. Mansouri, *Cosymplectic Jacobi-Jordan Algebras*, arXiv:2405.15785 (2024)
  (source licensed under CC0 1.0).
-/

public section

namespace JacobiJordan

open Module

/-! ### 1. Annihilator, Engel's theorem, and nonzero annihilator element -/

section Annihilator

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [IsScalarTower R A A]

/-- The annihilator submodule `Ann(A) = {x : A | ∀ y : A, x * y = 0}` of a Jacobi–Jordan
`R`-algebra `A`. -/
def annihilatorSubmodule : Submodule R A where
  carrier := {x : A | ∀ y : A, x * y = 0}
  zero_mem' y := zero_mul y
  add_mem' {a b} ha hb y := by rw [add_mul, ha y, hb y, add_zero]
  smul_mem' r a ha y := by rw [smul_mul_assoc, ha y, smul_zero]

variable {R A}

/-- Membership characterization of `JacobiJordan.annihilatorSubmodule`. -/
@[simp, grind =]
theorem mem_annihilatorSubmodule_iff {x : A} :
    x ∈ annihilatorSubmodule R A ↔ ∀ y : A, x * y = 0 :=
  Iff.rfl

/-- Unfolding characterization of `JacobiJordan.annihilatorSubmodule`. -/
theorem annihilatorSubmodule_def :
    (annihilatorSubmodule R A : Set A) = {x : A | ∀ y : A, x * y = 0} := by
  ext x
  exact mem_annihilatorSubmodule_iff

end Annihilator

section Engel

universe u v w

private lemma smul_three_eq_nsmul {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (v : M) : (3 : K) • v = (3 : ℕ) • v := by
  rw [← Nat.cast_smul_eq_nsmul K 3 v]
  norm_num

private lemma smul_two_eq_nsmul {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (v : M) : (2 : K) • v = (2 : ℕ) • v := by
  rw [← Nat.cast_smul_eq_nsmul K 2 v]
  norm_num

private lemma smul_four_eq_add {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (v : M) : (4 : K) • v = v + v + v + v := by
  calc (4 : K) • v = (2 + 2 : K) • v := by norm_num
    _ = (2 : K) • v + (2 : K) • v := add_smul 2 2 v
    _ = (2 : ℕ) • v + (2 : ℕ) • v := by rw [smul_two_eq_nsmul]
    _ = (v + v) + (v + v) := by rw [two_nsmul]
    _ = v + v + v + v := by abel

private lemma isRep_cube_eq_zero {K B V : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    [NonUnitalNonAssocCommRing B] [Module K B] [IsJacobiJordan B] [AddCommGroup V] [Module K V]
    {ρ : B →ₗ[K] Module.End K V} (hρ : IsRep ρ) (z : B) (w : V) :
    ρ z (ρ z (ρ z w)) = 0 := by
  have h3z : (3 : K) • ((z * z) * z) = 0 := by
    rw [smul_three_eq_nsmul]
    exact IsJacobiJordan.three_smul_self_mul_self_mul z
  have hzz : (z * z) * z = 0 := by
    have := congrArg ((3 : K)⁻¹ • ·) h3z
    simpa [smul_smul, inv_mul_cancel₀ h3] using this
  have hrep := (isRep_iff ρ).mp hρ
  have h1 : ρ (z * z) (ρ z w) = -ρ z (ρ z (ρ z w)) - ρ z (ρ z (ρ z w)) := hrep z z (ρ z w)
  have h2z : ρ z (ρ (z * z) w) = ρ z (-ρ z (ρ z w) - ρ z (ρ z w)) := by
    rw [hrep z z w]
  have hzero : ρ ((z * z) * z) w = 0 := by rw [hzz, map_zero, LinearMap.zero_apply]
  have hmain := hrep (z * z) z w
  rw [hzero, h1, h2z] at hmain
  have h4 : (4 : K) • ρ z (ρ z (ρ z w)) = 0 := by
    rw [smul_four_eq_add]
    have hsum : -(-(ρ z (ρ z (ρ z w))) - ρ z (ρ z (ρ z w))) -
        ρ z (-(ρ z (ρ z w)) - ρ z (ρ z w)) =
        ρ z (ρ z (ρ z w)) + ρ z (ρ z (ρ z w)) + ρ z (ρ z (ρ z w)) + ρ z (ρ z (ρ z w)) := by
      simp only [map_sub, map_neg, neg_sub]
      abel
    rw [← hsum, ← hmain]
  have h4ne : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have := congrArg ((4 : K)⁻¹ • ·) h4
  simpa [smul_smul, inv_mul_cancel₀ h4ne] using this

private lemma exists_nonzero_ker_of_cube_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V}
    (hf3 : ∀ w : V, f (f (f w)) = 0) {w : V} (hw : w ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  by_cases h1 : f w = 0
  · exact ⟨w, hw, h1⟩
  · by_cases h2 : f (f w) = 0
    · exact ⟨f w, h1, h2⟩
    · exact ⟨f (f w), h2, hf3 w⟩

private def jjQuotRepMap {K B : Type*} [Field K] [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (S : NonUnitalSubalgebra K B) (b : S) :
    Module.End K (B ⧸ S.toSubmodule) :=
  S.toSubmodule.mapQ S.toSubmodule (adjointRep K B (b : B)) fun _ hy ↦ S.mul_mem b.property hy

private lemma jjQuotRepMap_apply {K B : Type*} [Field K] [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (S : NonUnitalSubalgebra K B) (b : S) (y : B) :
    jjQuotRepMap S b (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((b : B) * y) :=
  rfl

private def jjQuotRep {K B : Type*} [Field K] [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (S : NonUnitalSubalgebra K B) :
    S →ₗ[K] Module.End K (B ⧸ S.toSubmodule) where
  toFun := jjQuotRepMap S
  map_add' b₁ b₂ := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      rw [LinearMap.add_apply, jjQuotRepMap_apply, jjQuotRepMap_apply, jjQuotRepMap_apply,
        ← Submodule.Quotient.mk_add]
      have hcoe : ((b₁ + b₂ : S) : B) = (b₁ : B) + (b₂ : B) := rfl
      rw [hcoe, add_mul]
  map_smul' r b := by
    refine LinearMap.ext fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      rw [LinearMap.smul_apply, RingHom.id_apply, jjQuotRepMap_apply, jjQuotRepMap_apply,
        ← Submodule.Quotient.mk_smul]
      have hcoe : ((r • b : S) : B) = r • (b : B) := rfl
      rw [hcoe, smul_mul_assoc]

private lemma jjQuotRep_apply {K B : Type*} [Field K] [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (S : NonUnitalSubalgebra K B) (b : S) (y : B) :
    jjQuotRep S b (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((b : B) * y) :=
  rfl

private lemma jjQuotRep_isRep {K B : Type*} [Field K] [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [IsJacobiJordan B]
    (S : NonUnitalSubalgebra K B) : IsRep (jjQuotRep S) := by
  rw [isRep_iff]
  intro b₁ b₂ q
  induction q using Submodule.Quotient.induction_on with
  | H y =>
    rw [jjQuotRep_apply, jjQuotRep_apply, jjQuotRep_apply, jjQuotRep_apply, jjQuotRep_apply,
      ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_sub]
    have hrep := (isRep_iff (adjointRep K B)).mp (isRep_adjointRep (R := K) (A := B))
      (b₁ : B) (b₂ : B) y
    simp only [adjointRep_apply] at hrep
    change Submodule.Quotient.mk (((b₁ : B) * (b₂ : B)) * y) =
      Submodule.Quotient.mk (-((b₁ : B) * ((b₂ : B) * y)) - (b₂ : B) * ((b₁ : B) * y))
    rw [hrep]

private lemma exists_max_proper_subalgebra {K B : Type*} [Field K]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [FiniteDimensional K B] (hpos : 0 < Module.finrank K B) :
    ∃ S : NonUnitalSubalgebra K B, S ≠ ⊤ ∧
      ∀ T : NonUnitalSubalgebra K B, S < T → T = ⊤ := by
  classical
  let Z : NonUnitalSubalgebra K B :=
    { toSubmodule := (⊥ : Submodule K B)
      mul_mem' := fun {a b} ha _ ↦ by
        rw [(Submodule.mem_bot K).mp ha, zero_mul]
        exact Submodule.zero_mem _ }
  have hZne : Z ≠ ⊤ := fun h ↦ by
    have h0 : Module.finrank K Z.toSubmodule =
        Module.finrank K (⊤ : NonUnitalSubalgebra K B).toSubmodule := by rw [h]
    have hZ0 : Module.finrank K Z.toSubmodule = 0 := finrank_bot K B
    have htop_sub : (⊤ : NonUnitalSubalgebra K B).toSubmodule = ⊤ :=
      Submodule.eq_top_iff'.mpr fun _ ↦ trivial
    rw [hZ0, htop_sub, finrank_top] at h0
    omega
  let P : ℕ → Prop := fun d ↦
    ∃ S : NonUnitalSubalgebra K B, S ≠ ⊤ ∧ Module.finrank K S.toSubmodule = d
  have hbot : P 0 := ⟨Z, hZne, finrank_bot K B⟩
  let n := Nat.findGreatest P (Module.finrank K B)
  have hn : P n := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) hbot
  obtain ⟨S, hSne, hSdim⟩ := hn
  refine ⟨S, hSne, fun T hST ↦ ?_⟩
  by_contra hTne
  have hdim_lt : Module.finrank K S.toSubmodule < Module.finrank K T.toSubmodule := by
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne hST.le fun heq ↦
      hST.ne (SetLike.coe_injective (congrArg (fun M : Submodule K B ↦ (M : Set B)) heq))
  have hT_dim_le : Module.finrank K T.toSubmodule ≤ Module.finrank K B :=
    Submodule.finrank_le T.toSubmodule
  have hle_n := Nat.le_findGreatest (P := P) hT_dim_le ⟨T, hTne, rfl⟩
  omega

private def adjoinOneMul {K B : Type*} [Field K] [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (S : NonUnitalSubalgebra K B) (z : B)
    (hSz : ∀ b ∈ S, b * z ∈ S) (hzz : z * z ∈ S.toSubmodule ⊔ Submodule.span K {z}) :
    NonUnitalSubalgebra K B where
  toSubmodule := S.toSubmodule ⊔ Submodule.span K {z}
  mul_mem' {u v} hu hv := by
    rcases Submodule.mem_sup.mp hu with ⟨b₁, hb₁, x₁, hx₁, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨b₂, hb₂, x₂, hx₂, rfl⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
    have h1 : b₁ * b₂ ∈ S.toSubmodule ⊔ Submodule.span K {z} :=
      Submodule.mem_sup_left (S.mul_mem hb₁ hb₂)
    have h2 : b₁ * (c₂ • z) ∈ S.toSubmodule ⊔ Submodule.span K {z} := by
      rw [mul_smul_comm]
      exact Submodule.mem_sup_left (S.toSubmodule.smul_mem c₂ (hSz b₁ hb₁))
    have h3 : (c₁ • z) * b₂ ∈ S.toSubmodule ⊔ Submodule.span K {z} := by
      rw [smul_mul_assoc, mul_comm z b₂]
      exact Submodule.mem_sup_left (S.toSubmodule.smul_mem c₁ (hSz b₂ hb₂))
    have h4 : (c₁ • z) * (c₂ • z) ∈ S.toSubmodule ⊔ Submodule.span K {z} := by
      rw [smul_mul_assoc, mul_smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hzz)
    rw [add_mul, mul_add, mul_add]
    exact add_mem (add_mem h1 h2) (add_mem h3 h4)

private lemma isJacobiJordan_subalgebra {K B : Type*} [Field K] [NonUnitalNonAssocCommRing B]
    [Module K B] [IsJacobiJordan B] (S : NonUnitalSubalgebra K B) : IsJacobiJordan S where
  jacobi x y z := Subtype.ext (IsJacobiJordan.jacobi (x : B) y z)

private lemma engel_aux_same {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∀ (n : ℕ) {B : Type u} [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B]
      [SMulCommClass K B B] [IsJacobiJordan B] [FiniteDimensional K B],
      Module.finrank K B = n →
      ∀ {V : Type u} [AddCommGroup V] [Module K V] [Nontrivial V]
        {ρ : B →ₗ[K] Module.End K V}, IsRep ρ →
      ∃ v : V, v ≠ 0 ∧ ∀ b : B, ρ b v = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ _ _ _ _ _ hn V _ _ _ ρ hρ
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton B := Module.finrank_zero_iff.mp hn
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun b ↦ by rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply]⟩
    · have hpos : 0 < Module.finrank K B := by omega
      obtain ⟨S, hSne, hSmax⟩ := exists_max_proper_subalgebra hpos
      have : Nontrivial (B ⧸ S.toSubmodule) := by
        rw [Submodule.Quotient.nontrivial_iff]
        intro htop
        apply hSne
        exact SetLike.coe_injective (congrArg (fun M : Submodule K B ↦ (M : Set B)) htop)
      have hS_lt_sub : S.toSubmodule < ⊤ :=
        lt_of_le_of_ne le_top fun htop ↦ hSne <| by
          ext x
          exact ⟨fun _ ↦ trivial, fun _ ↦ by
            change x ∈ S.toSubmodule
            rw [htop]
            trivial⟩
      have hS_lt : Module.finrank K S.toSubmodule < n := by
        rw [← hn]
        simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hS_lt_sub
      let _ : IsJacobiJordan S := isJacobiJordan_subalgebra S
      let _ : FiniteDimensional K S :=
        FiniteDimensional.finiteDimensional_submodule S.toSubmodule
      let ρS : S →ₗ[K] Module.End K V := ρ.comp S.toSubmodule.subtype
      have hρS : IsRep ρS := fun x y ↦ hρ x.val y.val
      obtain ⟨w₀, hw₀ne, hw₀⟩ := ih (Module.finrank K S.toSubmodule) hS_lt rfl hρS
      obtain ⟨qx, hqxne, hqx⟩ := ih (Module.finrank K S.toSubmodule) hS_lt rfl (jjQuotRep_isRep S)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S.toSubmodule qx
      have hx_not_mem : x ∉ S := by
        intro hxS
        exact hqxne ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr hxS)
      have hSx : ∀ b ∈ S, b * x ∈ S := fun b hb ↦ by
        have h := hqx ⟨b, hb⟩
        rw [jjQuotRep_apply, Submodule.Quotient.mk_eq_zero] at h
        exact h
      have hSxx : ∀ b ∈ S, b * (x * x) ∈ S := fun b hb ↦ by
        have hjac := IsJacobiJordan.jacobi b x x
        have hbx : x * b = b * x := mul_comm x b
        rw [hbx] at hjac
        have h2bxx : b * (x * x) = -((2 : K) • ((b * x) * x)) := by
          have hadd : b * (x * x) + (2 : K) • ((b * x) * x) = 0 := by
            rw [smul_two_eq_nsmul, two_nsmul]
            calc b * (x * x) + ((b * x) * x + (b * x) * x)
                = (b * x) * x + (x * x) * b + (b * x) * x := by
                  rw [mul_comm (x * x) b]; abel
              _ = 0 := hjac
          exact eq_neg_of_add_eq_zero_left hadd
        rw [h2bxx]
        exact neg_mem (S.toSubmodule.smul_mem 2 (hSx (b * x) (hSx b hb)))
      have hxxx0 : (x * x) * x = 0 := by
        have h3x : (3 : K) • ((x * x) * x) = 0 := by
          rw [smul_three_eq_nsmul]
          exact IsJacobiJordan.three_smul_self_mul_self_mul x
        have := congrArg ((3 : K)⁻¹ • ·) h3x
        simpa [smul_smul, inv_mul_cancel₀ h3] using this
      have hxxxx0 : (x * x) * (x * x) = 0 := by
        have hjac := IsJacobiJordan.jacobi x x (x * x)
        have h1 : x * (x * x) = 0 := by rw [mul_comm, hxxx0]
        rw [h1, hxxx0, zero_mul] at hjac
        simpa using hjac
      have hdecomp : ∃ z : B, z ∉ S ∧ (∀ b ∈ S, b * z ∈ S) ∧
          (⊤ : NonUnitalSubalgebra K B).toSubmodule = S.toSubmodule ⊔ Submodule.span K {z} := by
        by_cases hxxS : x * x ∈ S
        · let T := adjoinOneMul S x hSx (Submodule.mem_sup_left hxxS)
          have hST : S < T := lt_of_le_of_ne
            (fun y hy ↦ Submodule.mem_sup_left hy)
            (fun heq ↦ hx_not_mem (heq ▸ (Submodule.mem_sup_right
              (Submodule.mem_span_singleton_self x))))
          have hTtop : T = ⊤ := hSmax T hST
          exact ⟨x, hx_not_mem, hSx, by rw [← hTtop]; rfl⟩
        · let T := adjoinOneMul S (x * x) hSxx
            (Submodule.mem_sup_left (by rw [hxxxx0]; exact S.zero_mem))
          have hST : S < T := lt_of_le_of_ne
            (fun y hy ↦ Submodule.mem_sup_left hy)
            (fun heq ↦ hxxS (heq ▸ (Submodule.mem_sup_right
              (Submodule.mem_span_singleton_self (x * x)))))
          have hTtop : T = ⊤ := hSmax T hST
          exact ⟨x * x, hxxS, hSxx, by rw [← hTtop]; rfl⟩
      obtain ⟨z, _, hSz, htop⟩ := hdecomp
      let W : Submodule K V :=
        { carrier := {v : V | ∀ b ∈ S, ρ b v = 0}
          zero_mem' := fun b _ ↦ by simp
          add_mem' := fun {u v} hu hv b hb ↦ by simp [hu b hb, hv b hb]
          smul_mem' := fun r u hu b hb ↦ by simp [hu b hb] }
      have hW_nontriv : (w₀ : V) ∈ W := fun b hb ↦ hw₀ ⟨b, hb⟩
      let wW : W := ⟨w₀, hW_nontriv⟩
      have hwWne : wW ≠ 0 := fun h ↦ hw₀ne (congrArg Subtype.val h)
      have hz_pres : ∀ w : W, ρ z w.val ∈ W := fun w b hb ↦ by
        have hrep := (isRep_iff ρ).mp hρ b z w.val
        have hbzw : ρ (b * z) w.val = 0 := w.property (b * z) (hSz b hb)
        have hbw : ρ b w.val = 0 := w.property b hb
        calc ρ b (ρ z w.val)
            = -ρ (b * z) w.val - ρ z (ρ b w.val) := by
              rw [hrep]
              abel
          _ = 0 := by simp [hbzw, hbw]
      let f : Module.End K W :=
        { toFun := fun w ↦ ⟨ρ z w.val, hz_pres w⟩
          map_add' := fun u v ↦ Subtype.ext (map_add (ρ z) u.val v.val)
          map_smul' := fun r u ↦ Subtype.ext (map_smul (ρ z) r u.val) }
      have hf3 : ∀ w : W, f (f (f w)) = 0 := fun w ↦
        Subtype.ext <| isRep_cube_eq_zero h2 h3 hρ z w.val
      obtain ⟨vW, hvWne, hvW⟩ := exists_nonzero_ker_of_cube_eq_zero hf3 hwWne
      refine ⟨vW.val, fun h0 ↦ hvWne (Subtype.ext h0), fun b ↦ ?_⟩
      have hb_mem : b ∈ S.toSubmodule ⊔ Submodule.span K {z} := by
        rw [← htop]
        trivial
      rcases Submodule.mem_sup.mp hb_mem with ⟨s, hs, t, ht, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
      have h1 : ρ s vW.val = 0 := vW.property s hs
      have h2v : ρ z vW.val = 0 := congrArg Subtype.val hvW
      simp [map_add, map_smul, h1, h2v]

@[instance_reducible]
private def liftNonUnitalNonAssocCommRing (B : Type v) [NonUnitalNonAssocCommRing B] :
    NonUnitalNonAssocCommRing (ULift.{max v w} B) :=
  { (ULift.addCommGroup : AddCommGroup (ULift.{max v w} B)) with
    mul := fun x y ↦ .up (x.down * y.down)
    left_distrib := fun x y z ↦ by ext; exact left_distrib x.down y.down z.down
    right_distrib := fun x y z ↦ by ext; exact right_distrib x.down y.down z.down
    zero_mul := fun x ↦ by ext; exact zero_mul x.down
    mul_zero := fun x ↦ by ext; exact mul_zero x.down
    mul_comm := fun x y ↦ by ext; exact mul_comm x.down y.down }

private lemma exists_ne_zero_annihilated_of_isRep_aux {K : Type*} {B : Type v} {V : Type w}
    [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [IsJacobiJordan B] [FiniteDimensional K B]
    [AddCommGroup V] [Module K V] [Nontrivial V] {ρ : B →ₗ[K] Module.End K V}
    (hρ : IsRep ρ) : ∃ v : V, v ≠ 0 ∧ ∀ b : B, ρ b v = 0 := by
  let B' := ULift.{max v w} B
  let V' := ULift.{max v w} V
  let _ : NonUnitalNonAssocCommRing B' := liftNonUnitalNonAssocCommRing B
  let _ : Module K B' :=
    { smul := fun r x ↦ .up (r • x.down)
      one_smul := fun x ↦ by ext; exact one_smul K x.down
      mul_smul := fun r s x ↦ by ext; exact mul_smul r s x.down
      smul_zero := fun r ↦ by ext; exact smul_zero r
      smul_add := fun r x y ↦ by ext; exact smul_add r x.down y.down
      add_smul := fun r s x ↦ by ext; exact add_smul r s x.down
      zero_smul := fun x ↦ by ext; exact zero_smul K x.down }
  let _ : IsScalarTower K B' B' := ⟨fun r x y ↦ by ext; exact smul_mul_assoc r x.down y.down⟩
  let _ : SMulCommClass K B' B' :=
    ⟨fun r x y ↦ ULift.ext (smul_comm r x.down y.down)⟩
  let _ : IsJacobiJordan B' :=
    ⟨fun x y z ↦ by ext; exact IsJacobiJordan.jacobi x.down y.down z.down⟩
  let eB : B' ≃ₗ[K] B :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let _ : FiniteDimensional K B' := eB.symm.finiteDimensional
  let _ : AddCommGroup V' := ULift.addCommGroup
  let _ : Module K V' :=
    { smul := fun r x ↦ .up (r • x.down)
      one_smul := fun x ↦ by ext; exact one_smul K x.down
      mul_smul := fun r s x ↦ by ext; exact mul_smul r s x.down
      smul_zero := fun r ↦ by ext; exact smul_zero r
      smul_add := fun r x y ↦ by ext; exact smul_add r x.down y.down
      add_smul := fun r s x ↦ by ext; exact add_smul r s x.down
      zero_smul := fun x ↦ by ext; exact zero_smul K x.down }
  let _ : Nontrivial V' := by
    obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne V
    exact ⟨⟨.up v₁, .up v₂, fun h ↦ hne (congrArg ULift.down h)⟩⟩
  let eV : V' ≃ₗ[K] V :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ρ' : B' →ₗ[K] Module.End K V' :=
    { toFun := fun b ↦ eV.symm.toLinearMap.comp ((ρ b.down).comp eV.toLinearMap)
      map_add' := fun b₁ b₂ ↦ by
        refine LinearMap.ext fun v ↦ ULift.ext ?_
        exact congrArg (fun f : Module.End K V ↦ f (eV v)) (map_add ρ b₁.down b₂.down)
      map_smul' := fun r b ↦ by
        refine LinearMap.ext fun v ↦ ULift.ext ?_
        exact congrArg (fun f : Module.End K V ↦ f (eV v)) (map_smul ρ r b.down) }
  have hρ' : IsRep ρ' := by
    rw [isRep_iff]
    intro x y v
    have h := (isRep_iff ρ).mp hρ x.down y.down v.down
    ext
    exact h
  obtain ⟨v', hv', hann⟩ := engel_aux_same h2 h3 (Module.finrank K B') rfl hρ'
  refine ⟨v'.down, fun h0 ↦ hv' (by ext; exact h0), fun b ↦ ?_⟩
  have hb := congrArg ULift.down (hann (.up b))
  simpa [ρ', eV] using hb

/-- **Engel's theorem for Jacobi–Jordan representations**: every representation `ρ` of a
finite-dimensional Jacobi–Jordan algebra `B` over a field `K` of characteristic not `2` or `3`
on a nontrivial `K`-vector space `V` admits a nonzero vector annihilated by every element of `B`. -/
theorem exists_ne_zero_annihilated_of_isRep {K B V : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [IsJacobiJordan B] [FiniteDimensional K B]
    [AddCommGroup V] [Module K V] [Nontrivial V] {ρ : B →ₗ[K] Module.End K V}
    (hρ : IsRep ρ) : ∃ v : V, v ≠ 0 ∧ ∀ b : B, ρ b v = 0 :=
  exists_ne_zero_annihilated_of_isRep_aux h2 h3 hρ

/-- Every nontrivial finite-dimensional Jacobi–Jordan algebra over a field of characteristic not
`2` or `3` contains a nonzero element in its annihilator. -/
theorem exists_ne_zero_mem_annihilator {K A : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [IsJacobiJordan A] [FiniteDimensional K A]
    [Nontrivial A] : ∃ e : A, e ≠ 0 ∧ ∀ x : A, e * x = 0 := by
  obtain ⟨e, he, h⟩ := exists_ne_zero_annihilated_of_isRep h2 h3
    (isRep_adjointRep (R := K) (A := A))
  exact ⟨e, he, fun x ↦ by simpa [mul_comm e x] using h x⟩

end Engel

/-! ### 2. Symplectic Jacobi–Jordan algebras and associated right-skew-symmetric product -/

section Symplectic

variable {K A A₁ A₂ A₃ : Type*} [CommRing K] [NonUnitalNonAssocCommRing A] [Module K A]
  [NonUnitalNonAssocCommRing A₁] [Module K A₁] [NonUnitalNonAssocCommRing A₂] [Module K A₂]
  [NonUnitalNonAssocCommRing A₃] [Module K A₃]

/-- A bilinear form `ω` on a Jacobi–Jordan algebra `A` is a *symplectic structure* if `ω` is
alternating, nondegenerate, and satisfies the cyclic cocycle identity
`ω (x * y) z + ω (y * z) x + ω (z * x) y = 0`. -/
structure IsSymplectic (ω : LinearMap.BilinForm K A) : Prop where
  /-- Alternating condition `ω x x = 0`. -/
  isAlt : ω.IsAlt
  /-- Nondegeneracy of `ω`. -/
  nondegenerate : ω.Nondegenerate
  /-- Cyclic cocycle identity `ω (x * y) z + ω (y * z) x + ω (z * x) y = 0`. -/
  cyclic_mul (x y z : A) : ω (x * y) z + ω (y * z) x + ω (z * x) y = 0

/-- Unfolding characterization of `JacobiJordan.IsSymplectic`. -/
theorem isSymplectic_def (ω : LinearMap.BilinForm K A) :
    IsSymplectic ω ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧ ∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0 :=
  ⟨fun h ↦ ⟨h.isAlt, h.nondegenerate, h.cyclic_mul⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Simplification characterization of `JacobiJordan.IsSymplectic`. -/
@[simp, grind =]
theorem isSymplectic_iff {ω : LinearMap.BilinForm K A} :
    IsSymplectic ω ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧ ∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0 :=
  isSymplectic_def ω

/-- A finite-dimensional symplectic Jacobi–Jordan algebra over a field has even dimension. -/
theorem IsSymplectic.even_finrank {F V : Type*} [Field F] [NonUnitalNonAssocCommRing V]
    [Module F V] [FiniteDimensional F V] {ω : LinearMap.BilinForm F V} (hω : IsSymplectic ω) :
    Even (Module.finrank F V) :=
  hω.isAlt.even_finrank hω.nondegenerate

/-- An isomorphism of symplectic Jacobi–Jordan algebras `(A₁, ω₁) ≃ (A₂, ω₂)`: a Jacobi–Jordan
algebra isomorphism preserving the bilinear forms. -/
structure SymplecticEquiv (ω₁ : LinearMap.BilinForm K A₁)
    (ω₂ : LinearMap.BilinForm K A₂) extends JacobiJordanEquiv K A₁ A₂ where
  /-- Compatibility with the bilinear forms `ω₂ (φ x) (φ y) = ω₁ x y`. -/
  map_bilin' (x y : A₁) : ω₂ (toFun x) (toFun y) = ω₁ x y

namespace SymplecticEquiv

instance instEquivLike {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂} :
    EquivLike (SymplecticEquiv ω₁ ω₂) A₁ A₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv'
  right_inv e := e.right_inv'
  coe_injective' f g h₁ _ := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h₁

instance instLinearEquivClass {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂} :
    LinearEquivClass (SymplecticEquiv ω₁ ω₂) K A₁ A₂ where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

instance instMulHomClass {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂} :
    MulHomClass (SymplecticEquiv ω₁ ω₂) A₁ A₂ where
  map_mul e := e.map_mul'

/-- Extensionality for `JacobiJordan.SymplecticEquiv`. -/
@[ext]
theorem ext {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    {e₁ e₂ : SymplecticEquiv ω₁ ω₂} (h : ∀ x : A₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_bilin {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    (e : SymplecticEquiv ω₁ ω₂) (x y : A₁) : ω₂ (e x) (e y) = ω₁ x y :=
  e.map_bilin' x y

/-- Identity symplectic isomorphism `(A, ω) ≃ (A, ω)`. -/
@[expose] def refl (ω : LinearMap.BilinForm K A) : SymplecticEquiv ω ω where
  toLinearEquiv := LinearEquiv.refl K A
  map_mul' _ _ := rfl
  map_bilin' _ _ := rfl

@[simp, grind =]
theorem refl_apply (ω : LinearMap.BilinForm K A) (x : A) : refl ω x = x :=
  rfl

/-- Inverse symplectic isomorphism of a `SymplecticEquiv`. -/
@[expose] def symm {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    (e : SymplecticEquiv ω₁ ω₂) : SymplecticEquiv ω₂ ω₁ where
  toJacobiJordanEquiv := e.toJacobiJordanEquiv.symm
  map_bilin' x y := by
    have hx : e (e.toJacobiJordanEquiv.symm x) = x := e.toJacobiJordanEquiv.apply_symm_apply x
    have hy : e (e.toJacobiJordanEquiv.symm y) = y := e.toJacobiJordanEquiv.apply_symm_apply y
    have h := e.map_bilin' (e.toJacobiJordanEquiv.symm x) (e.toJacobiJordanEquiv.symm y)
    change ω₁ (e.toJacobiJordanEquiv.symm x) (e.toJacobiJordanEquiv.symm y) = ω₂ x y
    rw [← h]
    change ω₂ (e (e.toJacobiJordanEquiv.symm x)) (e (e.toJacobiJordanEquiv.symm y)) = ω₂ x y
    rw [hx, hy]

@[simp, grind =]
theorem symm_apply_apply {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    (e : SymplecticEquiv ω₁ ω₂) (x : A₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    (e : SymplecticEquiv ω₁ ω₂) (y : A₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of symplectic isomorphisms. -/
@[expose] def trans {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    {ω₃ : LinearMap.BilinForm K A₃} (e₁ : SymplecticEquiv ω₁ ω₂)
    (e₂ : SymplecticEquiv ω₂ ω₃) : SymplecticEquiv ω₁ ω₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' x y := by
    change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y)
    rw [map_mul, map_mul]
  map_bilin' x y := by
    change ω₃ (e₂ (e₁ x)) (e₂ (e₁ y)) = ω₁ x y
    rw [e₂.map_bilin, e₁.map_bilin]

@[simp, grind =]
theorem trans_apply {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    {ω₃ : LinearMap.BilinForm K A₃} (e₁ : SymplecticEquiv ω₁ ω₂)
    (e₂ : SymplecticEquiv ω₂ ω₃) (x : A₁) : e₁.trans e₂ x = e₂ (e₁ x) :=
  rfl

private theorem isSymplectic_of_symplecticEquiv {B₁ B₂ : Type*} [NonUnitalNonAssocCommRing B₁]
    [Module K B₁] [NonUnitalNonAssocCommRing B₂] [Module K B₂] {β₁ : LinearMap.BilinForm K B₁}
    {β₂ : LinearMap.BilinForm K B₂} (f : SymplecticEquiv β₁ β₂) (hf : IsSymplectic β₁) :
    IsSymplectic β₂ := by
  refine ⟨fun y ↦ ?_, ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun x y z ↦ ?_⟩
  · rw [← f.apply_symm_apply y, f.map_bilin]
    exact hf.isAlt _
  · rw [← f.apply_symm_apply y]
    have h0 : f.symm y = 0 := hf.nondegenerate.1 (f.symm y) fun w ↦ by
      have := hy (f w)
      rwa [← f.apply_symm_apply y, f.map_bilin] at this
    rw [h0, map_zero]
  · rw [← f.apply_symm_apply y]
    have h0 : f.symm y = 0 := hf.nondegenerate.2 (f.symm y) fun w ↦ by
      have := hy (f w)
      rwa [← f.apply_symm_apply y, f.map_bilin] at this
    rw [h0, map_zero]
  · rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, ← f.apply_symm_apply z]
    have hxy : f (f.symm x * f.symm y) = f (f.symm x) * f (f.symm y) := map_mul f _ _
    have hyz : f (f.symm y * f.symm z) = f (f.symm y) * f (f.symm z) := map_mul f _ _
    have hzx : f (f.symm z * f.symm x) = f (f.symm z) * f (f.symm x) := map_mul f _ _
    rw [← hxy, ← hyz, ← hzx, f.map_bilin, f.map_bilin, f.map_bilin]
    exact hf.cyclic_mul _ _ _

/-- Symplecticity is invariant under `SymplecticEquiv`. -/
theorem isSymplectic_iff {ω₁ : LinearMap.BilinForm K A₁} {ω₂ : LinearMap.BilinForm K A₂}
    (e : SymplecticEquiv ω₁ ω₂) : IsSymplectic ω₁ ↔ IsSymplectic ω₂ :=
  ⟨isSymplectic_of_symplecticEquiv e, isSymplectic_of_symplecticEquiv e.symm⟩

end SymplecticEquiv

end Symplectic

section SymplecticProduct

variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]

/-- The associated product `x ⊙ y` on a finite-dimensional symplectic Jacobi–Jordan algebra
`(A, ω)` characterized by `ω (x ⊙ y) z = ω x (y * z)`. -/
noncomputable def symplecticProduct (ω : LinearMap.BilinForm K A) (hnd : ω.Nondegenerate) :
    A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K (fun x y ↦ (ω.toDual hnd).symm ((ω x).comp (LinearMap.mulLeft K y)))
    (fun x₁ x₂ y ↦ by
      rw [← map_add]
      congr 1
      ext z
      simp [map_add])
    (fun r x y ↦ by
      rw [← map_smul]
      congr 1
      ext z
      simp [map_smul])
    (fun x y₁ y₂ ↦ by
      rw [← map_add]
      congr 1
      ext z
      simp [add_mul, map_add])
    (fun r x y ↦ by
      rw [← map_smul]
      congr 1
      ext z
      simp [smul_mul_assoc, map_smul])

/-- Defining adjunction identity `ω (symplecticProduct ω hnd x y) z = ω x (y * z)`. -/
@[simp, grind =]
theorem apply_symplecticProduct (ω : LinearMap.BilinForm K A) (hnd : ω.Nondegenerate)
    (x y z : A) : ω (symplecticProduct ω hnd x y) z = ω x (y * z) := by
  change ω ((ω.toDual hnd).symm ((ω x).comp (LinearMap.mulLeft K y))) z = ω x (y * z)
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

/-- Symmetry relation `x ⊙ y + y ⊙ x = x * y` for the associated symplectic product. -/
theorem symplecticProduct_add_swap {ω : LinearMap.BilinForm K A} (hω : IsSymplectic ω)
    (x y : A) :
    symplecticProduct ω hω.nondegenerate x y + symplecticProduct ω hω.nondegenerate y x =
      x * y := by
  refine eq_of_sub_eq_zero (hω.nondegenerate.1 _ fun z ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply,
    apply_symplecticProduct, apply_symplecticProduct]
  have h1 : ω x (y * z) = -ω (y * z) x := (hω.isAlt.neg_eq (y * z) x).symm
  have h2 : ω y (x * z) = -ω (z * x) y := by
    rw [mul_comm x z]
    exact (hω.isAlt.neg_eq (z * x) y).symm
  rw [h1, h2]
  have hc := hω.cyclic_mul x y z
  calc -ω (y * z) x + -ω (z * x) y - ω (x * y) z
      = -(ω (x * y) z + ω (y * z) x + ω (z * x) y) := by abel
    _ = 0 := by rw [hc, neg_zero]

/-- Right-skew-symmetry `(x, y, z)^⊙ + (x, z, y)^⊙ = 0` of the associated symplectic product
(where `(x, y, z)^⊙ = x ⊙ (y ⊙ z) + (x ⊙ y) ⊙ z` is the anti-associator). -/
theorem symplecticProduct_right_skew [IsJacobiJordan A] {ω : LinearMap.BilinForm K A}
    (hω : IsSymplectic ω) (x y z : A) :
    (symplecticProduct ω hω.nondegenerate x (symplecticProduct ω hω.nondegenerate y z) +
        symplecticProduct ω hω.nondegenerate (symplecticProduct ω hω.nondegenerate x y) z) +
      (symplecticProduct ω hω.nondegenerate x (symplecticProduct ω hω.nondegenerate z y) +
        symplecticProduct ω hω.nondegenerate (symplecticProduct ω hω.nondegenerate x z) y) = 0 := by
  refine hω.nondegenerate.1 _ fun w ↦ ?_
  have hsum :
      (symplecticProduct ω hω.nondegenerate x (symplecticProduct ω hω.nondegenerate y z) +
          symplecticProduct ω hω.nondegenerate (symplecticProduct ω hω.nondegenerate x y) z) +
        (symplecticProduct ω hω.nondegenerate x (symplecticProduct ω hω.nondegenerate z y) +
          symplecticProduct ω hω.nondegenerate (symplecticProduct ω hω.nondegenerate x z) y) =
      symplecticProduct ω hω.nondegenerate x (y * z) +
        symplecticProduct ω hω.nondegenerate (symplecticProduct ω hω.nondegenerate x y) z +
        symplecticProduct ω hω.nondegenerate (symplecticProduct ω hω.nondegenerate x z) y := by
    rw [← symplecticProduct_add_swap hω y z, map_add]
    abel
  rw [hsum]
  simp only [map_add, LinearMap.add_apply, apply_symplecticProduct]
  have hjac : (y * z) * w + (z * w) * y + (w * y) * z = 0 := IsJacobiJordan.jacobi y z w
  have hjac' : (y * z) * w + z * (y * w) + y * (z * w) = 0 := by
    rw [mul_comm (z * w) y, mul_comm (w * y) z, mul_comm w y] at hjac
    calc (y * z) * w + z * (y * w) + y * (z * w)
        = (y * z) * w + y * (z * w) + z * (y * w) := by abel
      _ = 0 := hjac
  calc ω x ((y * z) * w) + ω x (y * (z * w)) + ω x (z * (y * w))
      = ω x ((y * z) * w + z * (y * w) + y * (z * w)) := by
        simp only [map_add]
        abel
    _ = ω x 0 := by rw [hjac']
    _ = 0 := map_zero _

end SymplecticProduct

end JacobiJordan
