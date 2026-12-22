module

public import Mathlib.Algebra.Group.Graph
public import TauCeti.Algebra.Group.Primary.Decomposition
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Cyclic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.RankTwo.Basic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
public import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Basic

import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Graph
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Prod
import TauCeti.LinearAlgebra.FiniteBilinearModule.Primary.Subgroup

/-!
# Metabolic pairings, canonical hyperbolic modules, and primary criteria

A finite quadratic module `(A, q)` is metabolic when it possesses a quadratic Lagrangian `H ≤ A`
(`q|_H = 0` and `H = H⊥`). This file introduces the bilinear counterpart
`TauCeti.FiniteBilinearModule.IsMetabolic`, develops metabolic closure laws under orthogonal sums,
form negation, and opposite-form diagonals `A ⊥ (-A)`, constructs the canonical hyperbolic finite
bilinear and quadratic modules `H_bil(G)` and `H(G)` on `G × CharacterModule G` for any finite
abelian group `G`, establishes the split-metabolic recognition theorem characterizing modules
isometric to `H(G)` via complementary isotropic subgroups, exhibits non-hyperbolic metabolic odd
cyclic modules `q_θ^{(p)}(p^{2j})` alongside non-metabolic dyadic cyclic modules `q_θ^{(2)}(2^k)`,
and proves prime-by-prime primary decomposition criteria for Lagrangians, metabolicity, Gauss sums,
and modulo-`8` Gauss signs.

## Main declarations

* `TauCeti.FiniteBilinearModule.IsMetabolic`, `TauCeti.FiniteBilinearModule.isMetabolic_def`,
  `TauCeti.FiniteBilinearModule.isMetabolic_of_subsingleton`,
  `TauCeti.FiniteBilinearModule.IsMetabolic.isSquare_natCard`,
  `TauCeti.FiniteBilinearModule.Isometry.isMetabolic_iff`,
  `TauCeti.FiniteBilinearModule.IsMetabolic.prod`,
  `TauCeti.FiniteBilinearModule.isMetabolic_neg_iff`,
  `TauCeti.FiniteBilinearModule.IsNondegenerate.isMetabolic_prod_neg`,
  `TauCeti.FiniteQuadraticModule.isMetabolic_of_subsingleton`,
  `TauCeti.FiniteQuadraticModule.IsMetabolic.toFiniteBilinearModule`,
  `isMetabolic_toFiniteBilinearModule_and_not_isMetabolic_zmodStandard_two_prod`,
  `nontrivial_and_isMetabolic_bilinear_not_quadratic_zmodStandard_two_prod`,
  `TauCeti.FiniteQuadraticModule.IsMetabolic.prod`,
  `TauCeti.FiniteQuadraticModule.isMetabolic_neg_iff`,
  `TauCeti.FiniteQuadraticModule.IsNondegenerate.isMetabolic_prod_neg`: metabolic closure laws,
  diagonal metabolics, and separation of quadratic from bilinear metabolicity on `(ℤ/2ℤ)²`.
* `TauCeti.FiniteBilinearModule.hyperbolic`, `TauCeti.FiniteQuadraticModule.hyperbolic`,
  `TauCeti.FiniteQuadraticModule.gaussSum_hyperbolic`,
  `TauCeti.FiniteQuadraticModule.gaussSign_hyperbolic`,
  `TauCeti.FiniteQuadraticModule.hyperbolicCongr`,
  `TauCeti.FiniteQuadraticModule.hyperbolicNegIsometry`,
  `TauCeti.FiniteQuadraticModule.hyperbolicProdIsometry`,
  `TauCeti.FiniteQuadraticModule.dyadicUIsometryHyperbolic`: canonical hyperbolic modules
  `H_bil(G)` and `H(G)`, complementary Lagrangian axes, Gauss invariants, functoriality, negation
  and product isometries, and identification with `dyadicU k`.
* `TauCeti.FiniteQuadraticModule.isLagrangian_of_isCompl_of_isLagrangian`,
  `TauCeti.FiniteQuadraticModule.hyperbolicIsometryOfIsCompl`,
  `TauCeti.FiniteQuadraticModule.exists_isometry_hyperbolic_iff`,
  `TauCeti.FiniteQuadraticModule.exists_isometry_hyperbolic_iff_exists_isCompl_isIsotropic`:
  split-metabolic recognition theorem.
* `TauCeti.FiniteQuadraticModule.isLagrangian_zmultiples_oddCyclic_even_pow`,
  `TauCeti.FiniteQuadraticModule.isMetabolic_oddCyclic_even_pow`,
  `TauCeti.FiniteQuadraticModule.not_nonempty_isometry_hyperbolic_oddCyclic_even_pow`,
  `TauCeti.FiniteQuadraticModule.isMetabolic_and_not_hyperbolic_oddCyclic_nine`,
  `TauCeti.FiniteQuadraticModule.not_isMetabolic_dyadicCyclic`,
  `TauCeti.FiniteQuadraticModule.nontrivial_and_not_isMetabolic_dyadicCyclic_two`: even-exponent
  odd cyclic non-hyperbolic metabolics and non-metabolicity of dyadic cyclic generators.
* `TauCeti.FiniteBilinearModule.addSubgroup_eq_iff_primaryPart_eq`,
  `TauCeti.FiniteBilinearModule.subsingleton_primaryComponent_of_not_dvd`,
  `TauCeti.FiniteBilinearModule.isLagrangian_iff_primaryPart`,
  `TauCeti.FiniteQuadraticModule.isLagrangian_iff_primaryPart`,
  `TauCeti.FiniteBilinearModule.isMetabolic_iff_forall_primaryComponent`,
  `TauCeti.FiniteBilinearModule.isMetabolic_iff_forall_primeFactors`,
  `TauCeti.FiniteQuadraticModule.isMetabolic_iff_forall_primaryComponent`,
  `TauCeti.FiniteQuadraticModule.isMetabolic_iff_forall_primeFactors`,
  `TauCeti.FiniteQuadraticModule.gaussSum_eq_prod_primaryComponent`,
  `TauCeti.FiniteQuadraticModule.IsNondegenerate.gaussSign_eq_sum_primaryComponent`:
  local-to-global primary decomposition of Lagrangians, metabolicity, Gauss sums, and Gauss signs.
-/

@[expose] public section

namespace TauCeti

universe u v

/-! ## Bilinear metabolicity, canonical hyperbolic pairings, and primary criteria -/

namespace FiniteBilinearModule

section Metabolic

/-- A finite bilinear module is metabolic if it admits a Lagrangian subgroup (`H = H⊥`). -/
def IsMetabolic (A : FiniteBilinearModule) : Prop :=
  ∃ H : AddSubgroup A, A.IsLagrangian H

/-- Metabolicity of a finite bilinear module means that a bilinear Lagrangian exists. -/
@[grind =] theorem isMetabolic_def (A : FiniteBilinearModule) :
    A.IsMetabolic ↔ ∃ H : AddSubgroup A, A.IsLagrangian H := Iff.rfl

/-- Every subsingleton finite bilinear module is metabolic, with Lagrangian `⊥`. -/
theorem isMetabolic_of_subsingleton (A : FiniteBilinearModule.{u}) [Subsingleton A] :
    A.IsMetabolic := by
  refine A.isMetabolic_def.mpr ⟨⊥, (A.isLagrangian_def ⊥).mpr ?_⟩
  ext x
  exact ⟨fun _ ↦ (A.mem_orthogonalComplement_iff ⊥ x).mpr fun y _ ↦
    by rw [Subsingleton.elim y 0, pairing_zero_right],
    fun _ ↦ AddSubgroup.mem_bot.mpr (Subsingleton.elim x 0)⟩

/-- A nondegenerate metabolic finite bilinear module has square order. -/
theorem IsMetabolic.isSquare_natCard {A : FiniteBilinearModule} (h : A.IsMetabolic)
    (hA : A.IsNondegenerate) : IsSquare (Nat.card A) := by
  obtain ⟨H, hH⟩ := A.isMetabolic_def.mp h
  exact ⟨Nat.card H, by simpa only [pow_two] using (hH.card_sq hA).symm⟩

/-- An isometry of finite bilinear modules preserves and reflects metabolicity. -/
theorem Isometry.isMetabolic_iff {A B : FiniteBilinearModule} (f : Isometry A B) :
    A.IsMetabolic ↔ B.IsMetabolic := by
  rw [A.isMetabolic_def, B.isMetabolic_def]
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨H.map f.toAddEquiv, (f.isLagrangian_map_iff H).mpr hH⟩,
    fun ⟨H, hH⟩ ↦ ⟨H.map f.symm.toAddEquiv, (f.symm.isLagrangian_map_iff H).mpr hH⟩⟩

/-- The orthogonal direct sum of two metabolic finite bilinear modules is metabolic. -/
theorem IsMetabolic.prod {A B : FiniteBilinearModule} (hA : A.IsMetabolic) (hB : B.IsMetabolic) :
    (A.prod B).IsMetabolic := by
  obtain ⟨H, hH⟩ := A.isMetabolic_def.mp hA
  obtain ⟨K, hK⟩ := B.isMetabolic_def.mp hB
  exact (A.prod B).isMetabolic_def.mpr ⟨H.prod K, (A.isLagrangian_prod_iff B H K).mpr ⟨hH, hK⟩⟩

/-- Negating the pairing of a finite bilinear module preserves orthogonal complements. -/
@[simp, grind =] theorem orthogonalComplement_neg (A : FiniteBilinearModule) (H : AddSubgroup A) :
    A.neg.orthogonalComplement H = A.orthogonalComplement H := by
  ext x
  simp only [A.neg.mem_orthogonalComplement_iff, A.mem_orthogonalComplement_iff]
  exact forall₂_congr fun y _ ↦ by rw [A.neg_pairing, neg_eq_zero]

/-- Negating the pairing of a finite bilinear module preserves Lagrangian subgroups. -/
@[simp, grind =] theorem isLagrangian_neg_iff (A : FiniteBilinearModule) (H : AddSubgroup A) :
    A.neg.IsLagrangian H ↔ A.IsLagrangian H := by
  rw [A.neg.isLagrangian_def, A.isLagrangian_def, A.orthogonalComplement_neg]

/-- Negating the pairing of a finite bilinear module preserves metabolicity. -/
@[simp, grind =] theorem isMetabolic_neg_iff (A : FiniteBilinearModule) :
    A.neg.IsMetabolic ↔ A.IsMetabolic := by
  simp only [isMetabolic_def, isLagrangian_neg_iff]

/-- The graph of an additive homomorphism `f : A →+ B` is isotropic in `A ⊥ B` if and only if
`f` negates the bilinear pairing. -/
@[simp, grind =] theorem isIsotropic_graph_iff (A B : FiniteBilinearModule) (f : A →+ B) :
    (A.prod B).IsIsotropic f.graph ↔ ∀ x y, B.pairing (f x) (f y) = -A.pairing x y := by
  rw [(A.prod B).isIsotropic_def]
  refine ⟨fun h x y ↦ ?_, fun h ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ ↦ ?_⟩
  · have hxy := h (x, f x) (AddMonoidHom.mem_graph.mpr rfl)
      (y, f y) (AddMonoidHom.mem_graph.mpr rfl)
    rw [A.prod_pairing B] at hxy
    exact eq_neg_of_add_eq_zero_right hxy
  · rw [AddMonoidHom.mem_graph] at hx₁ hx₂
    rw [A.prod_pairing B, ← hx₁, ← hx₂, h x₁ x₂, add_neg_cancel]

/-- The graph of an additive equivalence reversing pairings is a bilinear Lagrangian when the
source is nondegenerate. -/
theorem isLagrangian_graph_of_map_pairing_eq_neg (A B : FiniteBilinearModule) (e : A ≃+ B)
    (he : ∀ x y, B.pairing (e x) (e y) = -A.pairing x y) (hA : A.IsNondegenerate) :
    (A.prod B).IsLagrangian (e : A →+ B).graph := by
  rw [(A.prod B).isLagrangian_def]
  refine le_antisymm (((A.prod B).isIsotropic_iff_le_orthogonalComplement _).mp
    ((isIsotropic_graph_iff A B e.toAddMonoidHom).mpr he)) fun ⟨x, y⟩ hxy ↦ ?_
  rw [AddMonoidHom.mem_graph]
  have hx : x = e.symm y := by
    apply hA.injective
    ext z
    have h1 := ((A.prod B).mem_orthogonalComplement_iff _ (x, y)).mp hxy (z, e z)
      (AddMonoidHom.mem_graph.mpr rfl)
    rw [A.prod_pairing B] at h1
    have h2 : A.pairing (e.symm y) z + B.pairing y (e z) = 0 := by
      have hsymm := he (e.symm y) z
      rw [e.apply_symm_apply] at hsymm
      rw [hsymm, add_neg_cancel]
    exact add_right_cancel (h1.trans h2.symm)
  change e x = y
  rw [hx, e.apply_symm_apply]

/-- For a nondegenerate finite bilinear module `A`, the diagonal subgroup `{(x, x) : x ∈ A}` is a
bilinear Lagrangian of `A ⊥ (-A)`. -/
theorem isLagrangian_diagonal_prod_neg {A : FiniteBilinearModule} (hA : A.IsNondegenerate) :
    (A.prod A.neg).IsLagrangian (AddEquiv.refl A : A →+ A).graph :=
  isLagrangian_graph_of_map_pairing_eq_neg A A.neg (AddEquiv.refl A) (fun x y ↦ A.neg_pairing x y)
    hA

/-- For any nondegenerate finite bilinear module `A`, the orthogonal direct sum `A ⊥ (-A)` is
metabolic, witnessed by the diagonal Lagrangian. -/
theorem IsNondegenerate.isMetabolic_prod_neg {A : FiniteBilinearModule}
    (hA : A.IsNondegenerate) : (A.prod A.neg).IsMetabolic :=
  (A.prod A.neg).isMetabolic_def.mpr ⟨_, isLagrangian_diagonal_prod_neg hA⟩

end Metabolic

/-! ### Canonical hyperbolic finite bilinear module `H_bil(G)` -/

section Hyperbolic

variable (G : Type u) [AddCommGroup G] [Finite G]

/-- The canonical hyperbolic finite bilinear module `H_bil(G)` on `G × CharacterModule G`, with
symmetric evaluation pairing `b((x₁, χ₁), (x₂, χ₂)) = χ₁(x₂) + χ₂(x₁)`. -/
def hyperbolic : FiniteBilinearModule.{u} where
  carrier := G × CharacterModule G
  pairing :=
    { toFun := fun z ↦
        { toFun := fun w ↦ z.2 w.1 + w.2 z.1
          map_zero' := by
            change z.2 0 + (0 : CharacterModule G) z.1 = 0; rw [map_zero, zero_add]; rfl
          map_add' := fun w₁ w₂ ↦ by
            change z.2 (w₁.1 + w₂.1) + ((w₁.2 : G →+ _) z.1 + (w₂.2 : G →+ _) z.1) = _
            rw [map_add]; exact add_add_add_comm _ _ _ _ }
      map_zero' := CharacterModule.ext _ fun w ↦ by
        change (0 : G →+ _) w.1 + w.2 0 = 0; rw [AddMonoidHom.zero_apply, map_zero, add_zero]
      map_add' := fun z₁ z₂ ↦ CharacterModule.ext _ fun w ↦ by
        change ((z₁.2 : G →+ _) w.1 + (z₂.2 : G →+ _) w.1) + w.2 (z₁.1 + z₂.1) = _
        rw [map_add]; exact add_add_add_comm _ _ _ _ }
  pairing_comm z w := add_comm (z.2 w.1) (w.2 z.1)

variable {G} in
/-- Evaluation formula `b((x₁, χ₁), (x₂, χ₂)) = χ₁ x₂ + χ₂ x₁` on `H_bil(G)`. -/
@[simp, grind =] theorem hyperbolic_pairing (z w : hyperbolic G) :
    (hyperbolic G).pairing z w = z.2 w.1 + w.2 z.1 := rfl

/-- The canonical hyperbolic finite bilinear module on `G` has order `|G|²`. -/
@[simp, grind =] theorem natCard_hyperbolic : Nat.card (hyperbolic G) = Nat.card G ^ 2 := by
  change Nat.card (G × CharacterModule G) = Nat.card G ^ 2
  rw [Nat.card_prod, natCard_characterModule, pow_two]

/-- The canonical hyperbolic finite bilinear module `H_bil(G)` is nondegenerate. -/
@[simp] theorem isNondegenerate_hyperbolic : (hyperbolic G).IsNondegenerate := by
  have key : ∀ z : G × CharacterModule G, (hyperbolic G).pairing z = 0 → z = 0 := by
    rintro ⟨x, χ⟩ h
    have hx : x = 0 := CharacterModule.eq_zero_of_character_apply fun ψ ↦ by
      have hψ : (hyperbolic G).pairing (x, χ) (0, ψ) = 0 := DFunLike.congr_fun h (0, ψ)
      rwa [hyperbolic_pairing (G := G) (x, χ) (0, ψ), map_zero, zero_add] at hψ
    have hχ : χ = 0 := CharacterModule.ext G fun y ↦ by
      have hy : (hyperbolic G).pairing (x, χ) (y, 0) = 0 := DFunLike.congr_fun h (y, 0)
      change χ y + 0 = 0 at hy
      rwa [add_zero] at hy
    exact Prod.ext hx hχ
  exact (hyperbolic G).isNondegenerate_iff_injective.mpr ((injective_iff_map_eq_zero _).mpr key)

private theorem natCard_prod_eq_left {A B : Type*} [AddGroup A] [AddGroup B] :
    Nat.card ((⊤ : AddSubgroup A).prod (⊥ : AddSubgroup B)) = Nat.card A := by
  rw [Nat.card_congr (AddSubgroup.prodEquiv (⊤ : AddSubgroup A) (⊥ : AddSubgroup B)).toEquiv]
  simp

private theorem natCard_prod_eq_right {A B : Type*} [AddGroup A] [AddGroup B] :
    Nat.card ((⊥ : AddSubgroup A).prod (⊤ : AddSubgroup B)) = Nat.card B := by
  rw [Nat.card_congr (AddSubgroup.prodEquiv (⊥ : AddSubgroup A) (⊤ : AddSubgroup B)).toEquiv]
  simp

/-- The first coordinate axis `G × {0}` is a bilinear Lagrangian of `H_bil(G)`. -/
@[simp] theorem isLagrangian_hyperbolic_top_prod_bot :
    (hyperbolic G).IsLagrangian
      ((⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G))) := by
  have hc : Nat.card ((⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G))) ^ 2 =
      Nat.card (hyperbolic G) := by rw [natCard_prod_eq_left, natCard_hyperbolic]
  refine IsIsotropic.isLagrangian_of_card_sq_eq
    (((hyperbolic G).isIsotropic_def).mpr fun z hz w hw ↦ ?_) (isNondegenerate_hyperbolic G) hc
  rw [hyperbolic_pairing, (AddSubgroup.mem_prod.mp hz).2, (AddSubgroup.mem_prod.mp hw).2]
  exact add_zero 0

/-- The second coordinate axis `{0} × CharacterModule G` is a bilinear Lagrangian of `H_bil(G)`. -/
@[simp] theorem isLagrangian_hyperbolic_bot_prod_top :
    (hyperbolic G).IsLagrangian
      ((⊥ : AddSubgroup G).prod (⊤ : AddSubgroup (CharacterModule G))) := by
  have hc : Nat.card ((⊥ : AddSubgroup G).prod (⊤ : AddSubgroup (CharacterModule G))) ^ 2 =
      Nat.card (hyperbolic G) := by
    rw [natCard_prod_eq_right, natCard_characterModule, natCard_hyperbolic]
  refine IsIsotropic.isLagrangian_of_card_sq_eq
    (((hyperbolic G).isIsotropic_def).mpr fun z hz w hw ↦ ?_) (isNondegenerate_hyperbolic G) hc
  rw [hyperbolic_pairing, (AddSubgroup.mem_prod.mp hz).1, (AddSubgroup.mem_prod.mp hw).1,
    map_zero, map_zero, add_zero]

/-- Every canonical hyperbolic finite bilinear module `H_bil(G)` is metabolic. -/
@[simp] theorem isMetabolic_hyperbolic : (hyperbolic G).IsMetabolic :=
  (hyperbolic G).isMetabolic_def.mpr ⟨_, isLagrangian_hyperbolic_top_prod_bot G⟩

end Hyperbolic

section ComplementCharacter

variable {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) {H K : AddSubgroup A}
  (hH : A.IsLagrangian H) (hHK : IsCompl H K)

/-- When `H` is a bilinear Lagrangian of a nondegenerate module `A` and `K` is an additive
complement of `H`, restricting the pairing to `K × H` yields an additive isomorphism
`K ≃+ CharacterModule H`. -/
noncomputable def complementCharacterEquiv : K ≃+ CharacterModule H :=
  AddEquiv.ofBijective ((A.pairingRestrict H).comp K.subtype) (by
    refine ⟨?_, fun χ ↦ ?_⟩
    · rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro k hk
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker,
        A.pairingRestrict_ker, ← A.isLagrangian_def H |>.mp hH] at hk
      exact Subtype.ext (AddSubgroup.disjoint_def.mp hHK.disjoint hk k.property)
    · obtain ⟨x, hx⟩ := hA.pairingRestrict_surjective H χ
      obtain ⟨h, hh, k, hk, rfl⟩ :=
        AddSubgroup.mem_sup.mp (hHK.sup_eq_top ▸ AddSubgroup.mem_top x)
      have hh0 : A.pairingRestrict H h = 0 := by
        rwa [← AddMonoidHom.mem_ker, A.pairingRestrict_ker, ← A.isLagrangian_def H |>.mp hH]
      have hmap := map_add (A.pairingRestrict H) h k
      rw [hh0, zero_add, hx] at hmap
      exact ⟨⟨k, hk⟩, hmap.symm⟩)

/-- Underlying additive homomorphism formula for `complementCharacterEquiv`. -/
theorem complementCharacterEquiv_def :
    (complementCharacterEquiv hA hH hHK : K →+ CharacterModule H) =
      (A.pairingRestrict H).comp K.subtype := rfl

/-- Evaluation of `complementCharacterEquiv` on `k ∈ K` and `h ∈ H` as `b(k, h)`. -/
@[simp, grind =] theorem complementCharacterEquiv_apply (k : K) (h : H) :
    complementCharacterEquiv hA hH hHK k h = A.pairing k.val h.val :=
  A.pairingRestrict_apply H k.val h

end ComplementCharacter

/-! ### Primary decomposition of bilinear Lagrangians and metabolicity -/

section Primary

/-- Two subgroups of a finite abelian group coincide if and only if their `p`-primary parts
coincide for every prime `p`. -/
theorem addSubgroup_eq_iff_primaryPart_eq {G : Type*} [AddCommGroup G] [Finite G]
    (H K : AddSubgroup G) :
    H = K ↔ ∀ p : ℕ, p.Prime → AddSubgroup.primaryPart H p = AddSubgroup.primaryPart K p := by
  have hle {M N : AddSubgroup G}
      (h : ∀ p : ℕ, p.Prime → AddSubgroup.primaryPart M p ≤ AddSubgroup.primaryPart N p) :
      M ≤ N := fun x hx ↦ by
    let xM : M := ⟨x, hx⟩
    let xd := (AddCommGroup.primaryDecomposition M).symm xM
    have hsum : x = ∑ p : (Nat.card M).primeFactors, ((xd p : M) : G) := by
      have happ := AddCommGroup.primaryDecomposition_apply M xd
      rw [AddEquiv.apply_symm_apply] at happ
      simpa only [map_sum, AddSubgroup.subtype_apply] using congrArg M.subtype happ
    rw [hsum]
    refine sum_mem fun p _ ↦ ?_
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp (xd p).property
    have hmemG : ((xd p : M) : G) ∈ AddCommGroup.primaryComponent G p.val :=
      AddCommGroup.mem_primaryComponent.mpr ⟨k, congrArg Subtype.val hk⟩
    exact (AddSubgroup.mem_primaryPart_iff N p.val ⟨((xd p : M) : G), hmemG⟩).mp
      (h p.val (Nat.prime_of_mem_primeFactors p.property)
        ((AddSubgroup.mem_primaryPart_iff M p.val _).mpr (xd p).val.property))
  exact ⟨fun h p _ ↦ h ▸ rfl,
    fun h ↦ le_antisymm (hle fun p hp ↦ (h p hp).le) (hle fun p hp ↦ (h p hp).symm.le)⟩

/-- The `p`-primary component of a finite abelian group `G` is a subsingleton whenever the prime
`p` does not divide `|G|`. -/
theorem subsingleton_primaryComponent_of_not_dvd {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ Nat.card G) :
    Subsingleton (AddCommGroup.primaryComponent G p) :=
  (Nat.card_eq_one_iff_unique.mp <| by
    rw [AddCommGroup.natCard_primaryComponent G hp,
      Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]).1

variable (A : FiniteBilinearModule)

/-- A subgroup of a finite bilinear module is Lagrangian if and only if its `p`-primary part is
Lagrangian in the restricted `p`-primary component for every prime `p`. -/
theorem isLagrangian_iff_primaryPart (H : AddSubgroup A) :
    A.IsLagrangian H ↔
      ∀ p : ℕ, p.Prime →
        (A.restrict (AddCommGroup.primaryComponent A p)).IsLagrangian
          (AddSubgroup.primaryPart H p) := by
  rw [A.isLagrangian_def, addSubgroup_eq_iff_primaryPart_eq]
  refine forall₂_congr fun p hp ↦ ?_
  rw [(A.restrict (AddCommGroup.primaryComponent A p)).isLagrangian_def,
    A.primaryPart_orthogonalComplement H hp]

private theorem isMetabolic_restrict_primaryComponent_of_not_dvd {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ Nat.card A) :
    (A.restrict (AddCommGroup.primaryComponent A p)).IsMetabolic := by
  have : Subsingleton (A.restrict (AddCommGroup.primaryComponent A p)) :=
    subsingleton_primaryComponent_of_not_dvd hp hndvd
  exact isMetabolic_of_subsingleton _

private noncomputable def primaryComponentsIsometryPi :
    Isometry A.primaryComponents
      (pi fun p : (Nat.card A).primeFactors ↦
        A.restrict (AddCommGroup.primaryComponent A p.val)) where
  toAddEquiv := AddEquiv.refl _
  map_pairing' x y := by rw [pi_pairing, primaryComponents_pairing]; rfl

/-- A finite bilinear module is metabolic if and only if its restriction to the `p`-primary
component is metabolic for every prime factor `p` of `|A|`. -/
theorem isMetabolic_iff_forall_primeFactors :
    A.IsMetabolic ↔
      ∀ p : (Nat.card A).primeFactors,
        (A.restrict (AddCommGroup.primaryComponent A p.val)).IsMetabolic := by
  refine ⟨fun ⟨H, hH⟩ p ↦ ⟨AddSubgroup.primaryPart H p.val,
    (isLagrangian_iff_primaryPart A H).mp hH p.val (Nat.prime_of_mem_primeFactors p.property)⟩,
    fun h ↦ ?_⟩
  rw [← A.primaryDecomposition.isMetabolic_iff, (primaryComponentsIsometryPi A).isMetabolic_iff]
  exact ⟨AddSubgroup.pi Set.univ fun p ↦ (h p).choose,
    (isLagrangian_pi_iff _ _).mpr fun p ↦ (h p).choose_spec⟩

/-- A finite bilinear module is metabolic if and only if its restriction to the `p`-primary
component is metabolic for every prime `p`. -/
theorem isMetabolic_iff_forall_primaryComponent :
    A.IsMetabolic ↔
      ∀ p : ℕ, p.Prime → (A.restrict (AddCommGroup.primaryComponent A p)).IsMetabolic := by
  rw [isMetabolic_iff_forall_primeFactors]
  refine ⟨fun h p hp ↦ ?_, fun h p ↦ h p.val (Nat.prime_of_mem_primeFactors p.property)⟩
  by_cases hdvd : p ∣ Nat.card A
  · exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩⟩
  · exact isMetabolic_restrict_primaryComponent_of_not_dvd A hp hdvd

end Primary

end FiniteBilinearModule

/-! ## Quadratic metabolic closure, hyperbolic modules `H(G)`, split recognition, and primaries -/

namespace FiniteQuadraticModule

/-! ### Quadratic metabolic closure laws and bilinear comparison -/

section Metabolic

/-- Every subsingleton finite quadratic module is metabolic, with Lagrangian `⊥`. -/
theorem isMetabolic_of_subsingleton (A : FiniteQuadraticModule.{u}) [Subsingleton A] :
    A.IsMetabolic := by
  obtain ⟨H, hH⟩ := A.toFiniteBilinearModule.isMetabolic_def.mp
    (FiniteBilinearModule.isMetabolic_of_subsingleton A.toFiniteBilinearModule)
  exact A.isMetabolic_def.mpr ⟨H, (A.isLagrangian_def H).mpr
    ⟨A.isIsotropic_def.mpr fun x _ ↦ by rw [Subsingleton.elim x 0, A.quadratic.map_zero], hH⟩⟩

/-- Every metabolic finite quadratic module has a metabolic underlying finite bilinear module. -/
theorem IsMetabolic.toFiniteBilinearModule {A : FiniteQuadraticModule} (h : A.IsMetabolic) :
    A.toFiniteBilinearModule.IsMetabolic := by
  obtain ⟨H, hH⟩ := (isMetabolic_def A).mp h
  exact (A.toFiniteBilinearModule.isMetabolic_def).mpr ⟨H, hH.toFiniteBilinearModule⟩

/-- Bilinear metabolicity does not imply quadratic metabolicity: the orthogonal double of
`zmodStandard 2` on `(ℤ/2ℤ)²` has a metabolic polar bilinear module, yet is not quadratically
metabolic. -/
theorem isMetabolic_toFiniteBilinearModule_and_not_isMetabolic_zmodStandard_two_prod :
    ((zmodStandard 2 even_two).prod (zmodStandard 2 even_two)).toFiniteBilinearModule.IsMetabolic ∧
      ¬ ((zmodStandard 2 even_two).prod (zmodStandard 2 even_two)).IsMetabolic := by
  obtain ⟨hL, hnot⟩ := isLagrangian_zmultiples_and_not_isMetabolic_zmodStandard_two_prod
  exact ⟨(FiniteBilinearModule.isMetabolic_def _).mpr ⟨_, hL⟩, hnot⟩

/-- The orthogonal double of `zmodStandard 2` on `(ℤ/2ℤ)²` is nontrivial and nondegenerate, has a
metabolic polar bilinear module, and is not quadratically metabolic. -/
theorem nontrivial_and_isMetabolic_bilinear_not_quadratic_zmodStandard_two_prod :
    Nontrivial ((zmodStandard 2 even_two).prod (zmodStandard 2 even_two)) ∧
      ((zmodStandard 2 even_two).prod (zmodStandard 2 even_two)).IsNondegenerate ∧
      ((zmodStandard 2 even_two).prod
        (zmodStandard 2 even_two)).toFiniteBilinearModule.IsMetabolic ∧
      ¬ ((zmodStandard 2 even_two).prod (zmodStandard 2 even_two)).IsMetabolic := by
  have hne : ((0, 0) : ZMod 2 × ZMod 2) ≠ (1, 0) := by decide
  exact ⟨⟨⟨(0, 0), (1, 0), hne⟩⟩, (isNondegenerate_prod _ _).mpr
    ⟨isNondegenerate_zmodStandard 2 even_two, isNondegenerate_zmodStandard 2 even_two⟩,
    isMetabolic_toFiniteBilinearModule_and_not_isMetabolic_zmodStandard_two_prod⟩

/-- The orthogonal sum of two metabolic finite quadratic modules is metabolic. -/
theorem IsMetabolic.prod {A B : FiniteQuadraticModule} (hA : A.IsMetabolic) (hB : B.IsMetabolic) :
    (A.prod B).IsMetabolic := by
  obtain ⟨H, hH⟩ := (isMetabolic_def A).mp hA
  obtain ⟨K, hK⟩ := (isMetabolic_def B).mp hB
  exact ((A.prod B).isMetabolic_def).mpr ⟨H.prod K, (A.isLagrangian_prod_iff B H K).mpr ⟨hH, hK⟩⟩

/-- Negating the quadratic form of a finite quadratic module preserves isotropic subgroups. -/
@[simp, grind =] theorem isIsotropic_neg_iff (A : FiniteQuadraticModule) (H : AddSubgroup A) :
    A.neg.IsIsotropic H ↔ A.IsIsotropic H := by
  refine (isIsotropic_def A.neg).trans ((forall₂_congr fun x _ ↦ ?_).trans (isIsotropic_def A).symm)
  change -A.quadratic x = 0 ↔ A.quadratic x = 0
  exact neg_eq_zero

/-- Negating the quadratic form of a finite quadratic module preserves quadratic Lagrangians. -/
@[simp, grind =] theorem isLagrangian_neg_iff (A : FiniteQuadraticModule) (H : AddSubgroup A) :
    A.neg.IsLagrangian H ↔ A.IsLagrangian H :=
  (isLagrangian_def A.neg H).trans <|
    (and_congr (A.isIsotropic_neg_iff H)
      (FiniteBilinearModule.isLagrangian_neg_iff A.toFiniteBilinearModule H)).trans
      (isLagrangian_def A H).symm

/-- Negating the quadratic form of a finite quadratic module preserves metabolicity. -/
@[simp high, grind =] theorem isMetabolic_neg_iff (A : FiniteQuadraticModule) :
    A.neg.IsMetabolic ↔ A.IsMetabolic := by
  rw [isMetabolic_def A.neg, isMetabolic_def A]
  exact exists_congr fun H ↦ A.isLagrangian_neg_iff H

/-- For a nondegenerate finite quadratic module `A`, the diagonal subgroup `{(x, x) : x ∈ A}` is a
quadratic Lagrangian of `A ⊥ (-A)`. -/
theorem isLagrangian_diagonal_prod_neg {A : FiniteQuadraticModule} (hA : A.IsNondegenerate) :
    (A.prod A.neg).IsLagrangian (AddEquiv.refl A : A →+ A).graph :=
  (A.isLagrangian_graph_iff A.neg (AddEquiv.refl A) hA).mpr fun x ↦ A.neg_quadratic x

/-- For any nondegenerate finite quadratic module `A`, the orthogonal direct sum `A ⊥ (-A)` is
metabolic, witnessed by the diagonal quadratic Lagrangian. -/
theorem IsNondegenerate.isMetabolic_prod_neg {A : FiniteQuadraticModule}
    (hA : A.IsNondegenerate) : (A.prod A.neg).IsMetabolic :=
  ((A.prod A.neg).isMetabolic_def).mpr ⟨_, isLagrangian_diagonal_prod_neg hA⟩

end Metabolic

/-! ### Canonical hyperbolic finite quadratic module `H(G)` -/

section Hyperbolic

variable (G : Type u) [AddCommGroup G] [Finite G]

/-- The canonical hyperbolic finite quadratic module `H(G)` on `G × CharacterModule G`, refining
`FiniteBilinearModule.hyperbolic G` via the evaluation quadratic map `q(x, χ) = χ(x)`. -/
def hyperbolic : FiniteQuadraticModule.{u} where
  toFiniteBilinearModule := FiniteBilinearModule.hyperbolic G
  quadratic := LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂' ℤ ℤ (fun (z w : G × CharacterModule G) ↦ z.2 w.1)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun z w₁ w₂ ↦ map_add z.2 w₁.1 w₂.1) (fun r z w ↦ map_zsmul z.2 r w.1))
  polar_eq_pairing' _ _ := by rw [LinearMap.BilinMap.polar_toQuadraticMap]; rfl

variable {G} in
/-- Evaluation formula `q(x, χ) = χ x` on the hyperbolic quadratic module `H(G)`. -/
@[simp, grind =] theorem hyperbolic_quadratic (z : hyperbolic G) :
    (hyperbolic G).quadratic z = z.2 z.1 := rfl

/-- The polar bilinear module of `H(G)` is `FiniteBilinearModule.hyperbolic G`. -/
theorem hyperbolic_toFiniteBilinearModule :
    (hyperbolic G).toFiniteBilinearModule = FiniteBilinearModule.hyperbolic G := rfl

variable {G} in
/-- Polar pairing formula `b((x₁, χ₁), (x₂, χ₂)) = χ₁ x₂ + χ₂ x₁` on `H(G)`. -/
@[simp, grind =] theorem hyperbolic_pairing (z w : hyperbolic G) :
    (hyperbolic G).toFiniteBilinearModule.pairing z w = z.2 w.1 + w.2 z.1 := rfl

/-- The canonical hyperbolic finite quadratic module `H(G)` has order `|G|²`. -/
@[simp, grind =] theorem natCard_hyperbolic : Nat.card (hyperbolic G) = Nat.card G ^ 2 :=
  FiniteBilinearModule.natCard_hyperbolic G

/-- The canonical hyperbolic finite quadratic module `H(G)` is nondegenerate. -/
@[simp] theorem isNondegenerate_hyperbolic : (hyperbolic G).IsNondegenerate :=
  FiniteBilinearModule.isNondegenerate_hyperbolic G

/-- The first coordinate axis `G × {0}` is a quadratic Lagrangian of `H(G)`. -/
@[simp] theorem isLagrangian_hyperbolic_top_prod_bot :
    (hyperbolic G).IsLagrangian
      ((⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G))) := by
  refine ((hyperbolic G).isLagrangian_def _).mpr
    ⟨((hyperbolic G).isIsotropic_def).mpr fun z hz ↦ ?_,
      FiniteBilinearModule.isLagrangian_hyperbolic_top_prod_bot G⟩
  rw [hyperbolic_quadratic, (AddSubgroup.mem_prod.mp hz).2]; rfl

/-- The second coordinate axis `{0} × CharacterModule G` is a quadratic Lagrangian of `H(G)`. -/
@[simp] theorem isLagrangian_hyperbolic_bot_prod_top :
    (hyperbolic G).IsLagrangian
      ((⊥ : AddSubgroup G).prod (⊤ : AddSubgroup (CharacterModule G))) := by
  refine ((hyperbolic G).isLagrangian_def _).mpr
    ⟨((hyperbolic G).isIsotropic_def).mpr fun z hz ↦ ?_,
      FiniteBilinearModule.isLagrangian_hyperbolic_bot_prod_top G⟩
  rw [hyperbolic_quadratic, (AddSubgroup.mem_prod.mp hz).1, map_zero]

omit [Finite G] in
/-- The two canonical Lagrangian axes `G × {0}` and `{0} × CharacterModule G` are complementary
additive subgroups of `G × CharacterModule G`. -/
theorem isCompl_hyperbolic_axes :
    IsCompl ((⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G)))
      ((⊥ : AddSubgroup G).prod (⊤ : AddSubgroup (CharacterModule G))) := by
  refine ⟨AddSubgroup.disjoint_def.mpr ?_, ?_⟩
  · intro z h1 h2
    exact Prod.ext (AddSubgroup.mem_prod.mp h2).1 (AddSubgroup.mem_prod.mp h1).2
  · rw [codisjoint_iff, AddSubgroup.eq_top_iff']
    rintro ⟨x, χ⟩
    have hx : (x, (0 : CharacterModule G)) ∈
        (⊤ : AddSubgroup G).prod (⊥ : AddSubgroup (CharacterModule G)) :=
      AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_top x, rfl⟩
    have hχ : ((0 : G), χ) ∈
        (⊥ : AddSubgroup G).prod (⊤ : AddSubgroup (CharacterModule G)) :=
      AddSubgroup.mem_prod.mpr ⟨rfl, AddSubgroup.mem_top χ⟩
    simpa using AddSubgroup.add_mem_sup hx hχ

/-- Every canonical hyperbolic finite quadratic module `H(G)` is metabolic. -/
@[simp high] theorem isMetabolic_hyperbolic : (hyperbolic G).IsMetabolic :=
  ((hyperbolic G).isMetabolic_def).mpr ⟨_, isLagrangian_hyperbolic_top_prod_bot G⟩

/-- The Gauss sum of the canonical hyperbolic finite quadratic module `H(G)` is `|G|`. -/
@[simp, grind =] theorem gaussSum_hyperbolic : (hyperbolic G).gaussSum = Nat.card G := by
  rw [gaussSum_eq_natCard_of_isLagrangian (isLagrangian_hyperbolic_top_prod_bot G)]
  exact_mod_cast FiniteBilinearModule.natCard_prod_eq_left (A := G) (B := CharacterModule G)

/-- The modulo-`8` Gauss-sum invariant of `H(G)` vanishes. -/
@[simp, grind =] theorem gaussSign_hyperbolic : (hyperbolic G).gaussSign = 0 :=
  gaussSign_eq_zero_of_isMetabolic (isMetabolic_hyperbolic G)

end Hyperbolic

/-! ### Functoriality and structural isometries of `H(G)` -/

section HyperbolicIsometries

section Functorial

variable {G₁ : Type u} {G₂ : Type v}
  [AddCommGroup G₁] [Finite G₁] [AddCommGroup G₂] [Finite G₂] (e : G₁ ≃+ G₂)

/-- Functorial isometry `H(G₁) ≅ H(G₂)` induced by an additive equivalence `e : G₁ ≃+ G₂`,
sending `(x, χ)` to `(e x, χ ∘ e⁻¹)`. -/
def hyperbolicCongr : Isometry (hyperbolic G₁) (hyperbolic G₂) where
  toLinearEquiv := (e.prodCongr
    { toFun := CharacterModule.dual (e.symm : G₂ →+ G₁).toIntLinearMap
      invFun := CharacterModule.dual (e : G₁ →+ G₂).toIntLinearMap
      left_inv := fun χ ↦ CharacterModule.ext G₁ fun x ↦ by
        change χ (e.symm (e x)) = χ x; rw [e.symm_apply_apply]
      right_inv := fun ψ ↦ CharacterModule.ext G₂ fun y ↦ by
        change ψ (e (e.symm y)) = ψ y; rw [e.apply_symm_apply]
      map_add' := fun _ _ ↦ CharacterModule.ext G₂ fun _ ↦ rfl }).toIntLinearEquiv
  map_app' z := by change z.2 (e.symm (e z.1)) = z.2 z.1; rw [e.symm_apply_apply]

/-- Forward evaluation of `hyperbolicCongr e` on `(x, χ)`. -/
@[simp, grind =] theorem hyperbolicCongr_apply (x : G₁) (χ : CharacterModule G₁) :
    hyperbolicCongr e (x, χ) =
      (e x, CharacterModule.dual (e.symm : G₂ →+ G₁).toIntLinearMap χ) := rfl

/-- Inverse evaluation of `hyperbolicCongr e` on `(y, ψ)`. -/
@[simp, grind =] theorem hyperbolicCongr_symm_apply (y : G₂) (ψ : CharacterModule G₂) :
    (hyperbolicCongr e).symm (y, ψ) =
      (e.symm y, CharacterModule.dual (e : G₁ →+ G₂).toIntLinearMap ψ) := rfl

/-- `hyperbolicCongr` sends the identity equivalence to the identity isometry on `H(G₁)`. -/
@[simp] theorem hyperbolicCongr_refl :
    hyperbolicCongr (AddEquiv.refl G₁) =
      QuadraticMap.IsometryEquiv.refl (hyperbolic G₁).quadratic :=
  DFunLike.ext _ _ fun _ ↦ Prod.ext rfl (CharacterModule.ext G₁ fun _ ↦ rfl)

/-- `hyperbolicCongr` respects composition of additive equivalences. -/
@[simp] theorem hyperbolicCongr_trans {G₃ : Type*} [AddCommGroup G₃] [Finite G₃] (e' : G₂ ≃+ G₃) :
    hyperbolicCongr (e.trans e') = (hyperbolicCongr e).trans (hyperbolicCongr e') :=
  DFunLike.ext _ _ fun _ ↦ Prod.ext rfl (CharacterModule.ext G₃ fun _ ↦ rfl)

end Functorial

section Neg

variable (G : Type u) [AddCommGroup G] [Finite G]

/-- Canonical self-anti-isometry `H(G) ≅ -H(G)` sending `(x, χ)` to `(x, -χ)`. -/
def hyperbolicNegIsometry : Isometry (hyperbolic G) (hyperbolic G).neg where
  toLinearEquiv := ((AddEquiv.refl G).prodCongr (AddEquiv.neg (CharacterModule G))).toIntLinearEquiv
  map_app' := fun ⟨x, χ⟩ ↦ by change -(-χ x) = χ x; exact neg_neg _

variable {G}

/-- Forward evaluation of `hyperbolicNegIsometry G` on `(x, χ)`. -/
@[simp, grind =] theorem hyperbolicNegIsometry_apply (x : G) (χ : CharacterModule G) :
    hyperbolicNegIsometry G (x, χ) = (x, -χ) := rfl

/-- Inverse evaluation of `hyperbolicNegIsometry G` on `(x, χ)`. -/
@[simp, grind =] theorem hyperbolicNegIsometry_symm_apply (x : G) (χ : CharacterModule G) :
    (hyperbolicNegIsometry G).symm (x, χ) = (x, -χ) := rfl

end Neg

section Prod

variable (G₁ : Type u) (G₂ : Type v) [AddCommGroup G₁] [Finite G₁] [AddCommGroup G₂] [Finite G₂]

/-- Canonical product decomposition isometry `H(G₁ × G₂) ≅ H(G₁) ⊥ H(G₂)`. -/
def hyperbolicProdIsometry :
    Isometry (hyperbolic (G₁ × G₂)) ((hyperbolic G₁).prod (hyperbolic G₂)) where
  toLinearEquiv := (((AddEquiv.refl (G₁ × G₂)).prodCongr
    { toFun := fun χ ↦
        (CharacterModule.dual (LinearMap.inl ℤ G₁ G₂) χ,
          CharacterModule.dual (LinearMap.inr ℤ G₁ G₂) χ)
      invFun := fun p ↦
        { toFun := fun z ↦ p.1 z.1 + p.2 z.2
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp [add_add_add_comm] }
      left_inv := fun χ ↦ CharacterModule.ext _ fun ⟨x₁, x₂⟩ ↦ by
        change χ (x₁, 0) + χ (0, x₂) = χ (x₁, x₂); rw [← map_add]; simp
      right_inv := fun ⟨χ₁, χ₂⟩ ↦ Prod.ext
        (CharacterModule.ext _ fun x₁ ↦ by change χ₁ x₁ + χ₂ 0 = χ₁ x₁; simp)
        (CharacterModule.ext _ fun x₂ ↦ by change χ₁ 0 + χ₂ x₂ = χ₂ x₂; simp)
      map_add' := fun _ _ ↦ Prod.ext
        (CharacterModule.ext _ fun _ ↦ rfl) (CharacterModule.ext _ fun _ ↦ rfl) }).trans
    (AddEquiv.prodProdProdComm G₁ G₂ (CharacterModule G₁) (CharacterModule G₂))).toIntLinearEquiv
  map_app' z := by change z.2 (z.1.1, 0) + z.2 (0, z.1.2) = z.2 z.1; rw [← map_add]; simp

variable {G₁ G₂}

/-- Forward evaluation of `hyperbolicProdIsometry G₁ G₂` on `((x₁, x₂), χ)`. -/
@[simp, grind =]
theorem hyperbolicProdIsometry_apply (x₁ : G₁) (x₂ : G₂) (χ : CharacterModule (G₁ × G₂)) :
    hyperbolicProdIsometry G₁ G₂ ((x₁, x₂), χ) =
      ((x₁, CharacterModule.dual (LinearMap.inl ℤ G₁ G₂) χ),
        (x₂, CharacterModule.dual (LinearMap.inr ℤ G₁ G₂) χ)) := rfl

/-- First coordinate of `(hyperbolicProdIsometry G₁ G₂).symm`. -/
@[simp, grind =] theorem hyperbolicProdIsometry_symm_fst (x₁ : G₁) (χ₁ : CharacterModule G₁)
    (x₂ : G₂) (χ₂ : CharacterModule G₂) :
    ((hyperbolicProdIsometry G₁ G₂).symm ((x₁, χ₁), (x₂, χ₂))).1 = (x₁, x₂) := rfl

/-- Evaluation of the character component of `(hyperbolicProdIsometry G₁ G₂).symm`. -/
@[simp, grind =] theorem hyperbolicProdIsometry_symm_snd_apply (x₁ : G₁) (χ₁ : CharacterModule G₁)
    (x₂ : G₂) (χ₂ : CharacterModule G₂) (y₁ : G₁) (y₂ : G₂) :
    ((hyperbolicProdIsometry G₁ G₂).symm ((x₁, χ₁), (x₂, χ₂))).2 (y₁, y₂) = χ₁ y₁ + χ₂ y₂ := rfl

end Prod

/-- Canonical isometry from Nikulin's dyadic hyperbolic plane `u^{(2)}(2^k)` onto `H(ℤ/2^kℤ)`. -/
noncomputable def dyadicUIsometryHyperbolic (k : ℕ) :
    Isometry (dyadicU k) (hyperbolic (ZMod (2 ^ k))) where
  toLinearEquiv := ((AddEquiv.refl (ZMod (2 ^ k))).prodCongr
    ((FiniteBilinearModule.zmodStandard (2 ^ k)).adjointEquiv
      (FiniteBilinearModule.isNondegenerate_zmodStandard (2 ^ k)))).toIntLinearEquiv
  map_app' := fun ⟨x, y⟩ ↦ by
    change ((FiniteBilinearModule.zmodStandard (2 ^ k)).adjointEquiv
      (FiniteBilinearModule.isNondegenerate_zmodStandard (2 ^ k)) y) x =
      (dyadicU k).quadratic (x, y)
    rw [FiniteBilinearModule.adjointEquiv_apply, FiniteBilinearModule.zmodStandard_pairing,
      dyadicU_quadratic, mul_comm]

/-- Forward evaluation of `dyadicUIsometryHyperbolic k` on `(x, y)`. -/
@[simp, grind =] theorem dyadicUIsometryHyperbolic_apply (k : ℕ) (x y : ZMod (2 ^ k)) :
    dyadicUIsometryHyperbolic k (x, y) =
      (x, (FiniteBilinearModule.zmodStandard (2 ^ k)).pairing y) := by
  change (x, (FiniteBilinearModule.zmodStandard (2 ^ k)).adjointEquiv
    (FiniteBilinearModule.isNondegenerate_zmodStandard (2 ^ k)) y) = _
  rw [FiniteBilinearModule.adjointEquiv_apply]

/-- Inverse evaluation of `dyadicUIsometryHyperbolic k` on `(x, χ)`. -/
@[simp, grind =] theorem dyadicUIsometryHyperbolic_symm_apply (k : ℕ) (x : ZMod (2 ^ k))
    (χ : CharacterModule (ZMod (2 ^ k))) :
    (dyadicUIsometryHyperbolic k).symm (x, χ) =
      (x, ((FiniteBilinearModule.zmodStandard (2 ^ k)).adjointEquiv
        (FiniteBilinearModule.isNondegenerate_zmodStandard (2 ^ k))).symm χ) := rfl

end HyperbolicIsometries

/-! ### Split-metabolic recognition theorem -/

section SplitRecognition

variable {A : FiniteQuadraticModule.{u}}

/-- In a nondegenerate finite quadratic module `A`, any quadratic-isotropic additive complement `K`
of a quadratic Lagrangian `H` is itself a quadratic Lagrangian. -/
theorem isLagrangian_of_isCompl_of_isLagrangian (hA : A.IsNondegenerate) {H K : AddSubgroup A}
    (hH : A.IsLagrangian H) (hHK : IsCompl H K) (hK : A.IsIsotropic K) : A.IsLagrangian K := by
  have hmul : Nat.card H * Nat.card K = Nat.card A := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (Submodule.prodEquivOfIsCompl H.toIntSubmodule K.toIntSubmodule
      (AddSubgroup.toIntSubmodule.isCompl hHK)).toEquiv
  have hsqH : Nat.card H * Nat.card H = Nat.card A := by
    rw [← pow_two]
    exact hH.toFiniteBilinearModule.card_sq hA
  have hHK_card : Nat.card K = Nat.card H :=
    Nat.mul_left_cancel (Nat.card_pos (α := H)) (hmul.trans hsqH.symm)
  exact hK.isLagrangian_of_card_sq_eq hA (by rw [hHK_card, pow_two, hsqH])

/-- Given a quadratic Lagrangian `H ≤ A` and a quadratic-isotropic additive complement `K ≤ A` in a
nondegenerate finite quadratic module `A`, addition composed with the inverse Pontryagin
restriction equivalence `CharacterModule H ≃+ K` defines a quadratic isometry `H(H) ≅ A`. -/
noncomputable def hyperbolicIsometryOfIsCompl (hA : A.IsNondegenerate) {H K : AddSubgroup A}
    (hH : A.IsLagrangian H) (hHK : IsCompl H K) (hK : A.IsIsotropic K) :
    Isometry (hyperbolic H) A where
  toLinearEquiv := (((AddEquiv.refl H).prodCongr
    (FiniteBilinearModule.complementCharacterEquiv hA
      hH.toFiniteBilinearModule hHK).symm).toIntLinearEquiv).trans
    (Submodule.prodEquivOfIsCompl H.toIntSubmodule K.toIntSubmodule
      (AddSubgroup.toIntSubmodule.isCompl hHK))
  map_app' := fun ⟨h, χ⟩ ↦ by
    set k := (FiniteBilinearModule.complementCharacterEquiv hA
      hH.toFiniteBilinearModule hHK).symm χ
    have hqH : A.quadratic h.val = 0 := (A.isIsotropic_def.mp hH.isIsotropic) h.val h.property
    have hqK : A.quadratic k.val = 0 := (A.isIsotropic_def.mp hK) k.val k.property
    change A.quadratic ((h : A) + (k : A)) = χ h
    rw [QuadraticMap.map_add A.quadratic, hqH, hqK, add_zero, zero_add,
      A.polar_eq_pairing, A.toFiniteBilinearModule.pairing_comm]
    have hk := (FiniteBilinearModule.complementCharacterEquiv hA
      hH.toFiniteBilinearModule hHK).apply_symm_apply χ
    exact (FiniteBilinearModule.complementCharacterEquiv_apply hA
      hH.toFiniteBilinearModule hHK k h).symm.trans (DFunLike.congr_fun hk h)

/-- Forward evaluation of `hyperbolicIsometryOfIsCompl` on `(h, χ)`. -/
@[simp, grind =]
theorem hyperbolicIsometryOfIsCompl_apply (hA : A.IsNondegenerate) {H K : AddSubgroup A}
    (hH : A.IsLagrangian H) (hHK : IsCompl H K) (hK : A.IsIsotropic K)
    (h : H) (χ : CharacterModule H) :
    hyperbolicIsometryOfIsCompl hA hH hHK hK (h, χ) =
      (h : A) + ((FiniteBilinearModule.complementCharacterEquiv hA
        hH.toFiniteBilinearModule hHK).symm χ : A) := rfl

/-- **Split-metabolic recognition theorem.** A nondegenerate finite quadratic module `A` is
isometric to `H(G)` for some finite abelian group `G` if and only if `A` admits a pair of
complementary quadratic-Lagrangian subgroups. -/
theorem exists_isometry_hyperbolic_iff (hA : A.IsNondegenerate) :
    (∃ (G : Type u) (_ : AddCommGroup G) (_ : Finite G), Nonempty (Isometry (hyperbolic G) A)) ↔
      ∃ H K : AddSubgroup A, IsCompl H K ∧ A.IsLagrangian H ∧ A.IsLagrangian K := by
  refine ⟨?_, fun ⟨H, K, hHK, hH, hK⟩ ↦ ⟨H, inferInstance, inferInstance,
    ⟨hyperbolicIsometryOfIsCompl hA hH hHK hK.isIsotropic⟩⟩⟩
  rintro ⟨G, instG, instFin, ⟨f⟩⟩
  let L₁ : AddSubgroup (hyperbolic G) := (⊤ : AddSubgroup G).prod ⊥
  let L₂ : AddSubgroup (hyperbolic G) := (⊥ : AddSubgroup G).prod ⊤
  exact ⟨f.toAddEquiv.mapAddSubgroup L₁, f.toAddEquiv.mapAddSubgroup L₂,
    OrderIso.isCompl f.toAddEquiv.mapAddSubgroup (isCompl_hyperbolic_axes G),
    (f.isLagrangian_map_iff L₁).mpr (isLagrangian_hyperbolic_top_prod_bot G),
    (f.isLagrangian_map_iff L₂).mpr (isLagrangian_hyperbolic_bot_prod_top G)⟩

/-- Equivalent formulation of split-metabolic recognition requiring only quadratic isotropy on the
complementary subgroup `K`. -/
theorem exists_isometry_hyperbolic_iff_exists_isCompl_isIsotropic (hA : A.IsNondegenerate) :
    (∃ (G : Type u) (_ : AddCommGroup G) (_ : Finite G), Nonempty (Isometry (hyperbolic G) A)) ↔
      ∃ H K : AddSubgroup A, IsCompl H K ∧ A.IsLagrangian H ∧ A.IsIsotropic K := by
  rw [exists_isometry_hyperbolic_iff hA]
  exact ⟨fun ⟨H, K, hHK, hH, hK⟩ ↦ ⟨H, K, hHK, hH, hK.isIsotropic⟩,
    fun ⟨H, K, hHK, hH, hK⟩ ↦
      ⟨H, K, hHK, hH, isLagrangian_of_isCompl_of_isLagrangian hA hH hHK hK⟩⟩

end SplitRecognition

/-! ### Non-hyperbolic odd cyclic metabolics and non-metabolic dyadic cyclics -/

section CyclicExamples

/-- For any odd natural number `p`, `j ≥ 0`, and `θ` coprime to `p`, the cyclic subgroup generated
by `p^j` is a quadratic Lagrangian of `oddCyclic (p ^ (2 * j)) hp.pow θ`. -/
theorem isLagrangian_zmultiples_oddCyclic_even_pow {p : ℕ} (hp : Odd p) (j : ℕ) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) :
    (oddCyclic (p ^ (2 * j)) hp.pow θ).IsLagrangian
      (AddSubgroup.zmultiples ((p ^ j : ℕ) : ZMod (p ^ (2 * j)))) := by
  have hp0 : p ≠ 0 := hp.pos.ne'
  have hnondeg : (oddCyclic (p ^ (2 * j)) hp.pow θ).IsNondegenerate :=
    (isNondegenerate_oddCyclic_iff (p ^ (2 * j)) hp.pow θ).mpr
      (by simpa only [Nat.cast_pow] using hθ.pow_left)
  have hq0 :
      (oddCyclic (p ^ (2 * j)) hp.pow θ).quadratic ((p ^ j : ℕ) : ZMod (p ^ (2 * j))) = 0 := by
    rw [show ((p ^ j : ℕ) : ZMod (p ^ (2 * j))) = (((p ^ j : ℕ) : ℤ) : ZMod (p ^ (2 * j))) by
      rw [Int.cast_natCast], oddCyclic_quadratic_intCast]
    obtain ⟨t, ht⟩ := hp.pow (n := 2 * j)
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨θ * (t + 1), ?_⟩
    have htq : ((p ^ (2 * j) : ℕ) : ℚ) = 2 * t + 1 := by exact_mod_cast ht
    have hsq : (((p ^ j : ℕ) : ℤ) : ℚ) ^ 2 = ((p ^ (2 * j) : ℕ) : ℚ) := by
      push_cast; rw [← pow_mul, mul_comm j 2]
    have h2m : ((p ^ (2 * j) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero (2 * j) hp0)
    rw [zsmul_eq_mul, hsq]; rw [htq] at *; push_cast; field_simp; ring
  have hiso := ((oddCyclic (p ^ (2 * j)) hp.pow θ).isIsotropic_zmultiples_iff _).mpr
    (((oddCyclic (p ^ (2 * j)) hp.pow θ).isIsotropicElem_def _).mpr hq0)
  have hcard : Nat.card (AddSubgroup.zmultiples ((p ^ j : ℕ) : ZMod (p ^ (2 * j)))) ^ 2 =
      Nat.card (oddCyclic (p ^ (2 * j)) hp.pow θ) := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe (p ^ j) (pow_ne_zero (2 * j) hp0),
      natCard_oddCyclic, Nat.gcd_eq_right (pow_dvd_pow p (by omega)), two_mul, pow_add,
      Nat.mul_div_cancel _ (pow_pos hp.pos j), pow_two]
  exact hiso.isLagrangian_of_card_sq_eq hnondeg hcard

/-- Every nondegenerate even-exponent odd cyclic generator `q_θ^{(p)}(p^{2j})` is metabolic. -/
theorem isMetabolic_oddCyclic_even_pow {p : ℕ} (hp : Odd p) (j : ℕ) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) :
    (oddCyclic (p ^ (2 * j)) hp.pow θ).IsMetabolic :=
  (isMetabolic_def _).mpr ⟨_, isLagrangian_zmultiples_oddCyclic_even_pow hp j hθ⟩

/-- For any odd prime `p` and `j ≥ 1`, the odd cyclic module `oddCyclic (p ^ (2 * j)) hp.pow θ` is
not isometric to `H(G)` for any finite abelian group `G`, because `H(G)` of order `p^{2j}` is
annihilated by `p^j` whereas `ℤ/p^{2j}ℤ` has exponent `p^{2j}`. -/
theorem not_nonempty_isometry_hyperbolic_oddCyclic_even_pow
    {p : ℕ} [Fact p.Prime] (hp : Odd p) {j : ℕ} (hj : 1 ≤ j) (θ : ℤ)
    {G : Type u} [AddCommGroup G] [Finite G] :
    ¬ Nonempty (Isometry (hyperbolic G) (oddCyclic (p ^ (2 * j)) hp.pow θ)) := by
  rintro ⟨f⟩
  let e : G × CharacterModule G ≃+ ZMod (p ^ (2 * j)) := f.toAddEquiv
  have hcard_sq : Nat.card G ^ 2 = (p ^ j) ^ 2 :=
    (natCard_hyperbolic G).symm.trans <| (Nat.card_congr e.toEquiv).trans <|
      (natCard_oddCyclic (p ^ (2 * j)) hp.pow θ).trans (by rw [← pow_mul, mul_comm])
  have hcard : Nat.card G = p ^ j := Nat.pow_left_injective (by decide : 2 ≠ 0) hcard_sq
  have hkillG (x : G) : p ^ j • x = 0 := hcard ▸ card_nsmul_eq_zero' (x := x)
  have hkillC (χ : CharacterModule G) : p ^ j • χ = 0 := CharacterModule.ext G fun x ↦ by
    change p ^ j • χ x = 0; rw [← map_nsmul, hkillG x, map_zero]
  obtain ⟨z, hz⟩ := e.surjective 1
  have hz0 : p ^ j • z = 0 := Prod.ext (hkillG z.1) (hkillC z.2)
  have h1 : p ^ j • (1 : ZMod (p ^ (2 * j))) = 0 := by rw [← hz, ← map_nsmul, hz0, map_zero]
  rw [nsmul_one, ZMod.natCast_eq_zero_iff] at h1
  exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos j)
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)) h1

/-- Concrete nontrivial witness: Nikulin's odd cyclic module `q_1^{(3)}(9)` on `ℤ/9ℤ` is
nontrivial, nondegenerate, and metabolic, yet not isometric to `H(G)` for any finite abelian
group `G`. -/
theorem isMetabolic_and_not_hyperbolic_oddCyclic_nine :
    Nontrivial (oddCyclic 9 (by decide) 1) ∧
      (oddCyclic 9 (by decide) 1).IsNondegenerate ∧
      (oddCyclic 9 (by decide) 1).IsMetabolic ∧
      ∀ (G : Type u) [AddCommGroup G] [Finite G],
        ¬ Nonempty (Isometry (hyperbolic G) (oddCyclic 9 (by decide) 1)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : ((0 : ZMod 9) ≠ (1 : ZMod 9)) := by decide
  exact ⟨⟨⟨(0 : ZMod 9), (1 : ZMod 9), hne⟩⟩,
    (isNondegenerate_oddCyclic_iff 9 (by decide) 1).mpr isCoprime_one_right,
    isMetabolic_oddCyclic_even_pow (p := 3) (by decide) 1 isCoprime_one_right, fun G _ _ ↦
      not_nonempty_isometry_hyperbolic_oddCyclic_even_pow (p := 3) (by decide) (j := 1)
        (le_refl 1) 1⟩

/-- No nondegenerate dyadic cyclic generator `q_θ^{(2)}(2^k)` (`k ≥ 1`, `θ` odd) is metabolic,
even when `k` is even, because its modulo-`8` Gauss-sum invariant is odd. -/
theorem not_isMetabolic_dyadicCyclic (k : ℕ) [NeZero k] {θ : ℤ} (hθ : Odd θ) :
    ¬ (dyadicCyclic k θ).IsMetabolic := by
  intro hmet
  have h0 := gaussSign_eq_zero_of_isMetabolic hmet
  rw [gaussSign_dyadicCyclic k hθ] at h0
  obtain ⟨t, rfl⟩ := hθ
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h0
  set w := ((2 * t + 1) ^ 2 - 1) / 8
  have hm' : 2 * t + 1 + 4 * (k : ℤ) * w = 8 * m := hm
  have hrem := congrArg (· % 2) hm'
  rw [show 2 * t + 1 + 4 * (k : ℤ) * w = 1 + 2 * (t + 2 * ((k : ℤ) * w)) by ring,
    show (8 : ℤ) * m = 2 * (4 * m) by ring,
    Int.add_mul_emod_self_left, Int.mul_emod_right] at hrem
  norm_num at hrem

/-- Concrete nontrivial non-metabolic witnesses: Nikulin's even-exponent dyadic cyclic generator
`q_1^{(2)}(4)` on `ℤ/4ℤ` (`|A| = 4` a square) is nontrivial, nondegenerate, and not quadratically
metabolic, while `q_1^{(2)}(2)` on `ℤ/2ℤ` is nontrivial, nondegenerate, and neither quadratically
nor bilinearly metabolic. -/
theorem nontrivial_and_not_isMetabolic_dyadicCyclic_two :
    Nontrivial (dyadicCyclic 2 1) ∧
      (dyadicCyclic 2 1).IsNondegenerate ∧
      ¬ (dyadicCyclic 2 1).IsMetabolic ∧
      Nontrivial (dyadicCyclic 1 1) ∧
      ¬ (dyadicCyclic 1 1).toFiniteBilinearModule.IsMetabolic := by
  have hne4 : ((0 : ZMod (2 ^ 2)) ≠ (1 : ZMod (2 ^ 2))) := by decide
  have hne2 : ((0 : ZMod (2 ^ 1)) ≠ (1 : ZMod (2 ^ 1))) := by decide
  refine ⟨⟨⟨(0 : ZMod (2 ^ 2)), (1 : ZMod (2 ^ 2)), hne4⟩⟩,
    (isNondegenerate_dyadicCyclic_iff 2 1).mpr odd_one,
    not_isMetabolic_dyadicCyclic 2 odd_one,
    ⟨⟨(0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1)), hne2⟩⟩, fun hbil ↦ ?_⟩
  obtain ⟨r, hr⟩ := hbil.isSquare_natCard ((isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one)
  rw [show Nat.card (dyadicCyclic 1 1).toFiniteBilinearModule = 2 from Nat.card_zmod 2] at hr
  rcases le_or_gt r 1 with hr1 | hr2
  · interval_cases r <;> omega
  · nlinarith

end CyclicExamples

/-! ### Primary decomposition of quadratic Lagrangians, metabolicity, and Gauss invariants -/

section Primary

variable (A : FiniteQuadraticModule)

/-- A subgroup of a finite quadratic module is Lagrangian if and only if its `p`-primary part is
Lagrangian in the restricted `p`-primary component for every prime `p`. -/
theorem isLagrangian_iff_primaryPart (H : AddSubgroup A) :
    A.IsLagrangian H ↔
      ∀ p : ℕ, p.Prime →
        (A.restrict (AddCommGroup.primaryComponent A p)).IsLagrangian
          (AddSubgroup.primaryPart H p) := by
  rw [A.isLagrangian_def, A.isIsotropic_iff_primaryPart,
    A.toFiniteBilinearModule.isLagrangian_iff_primaryPart]
  exact ⟨fun ⟨hiso, hlag⟩ p hp ↦
      ((A.restrict (AddCommGroup.primaryComponent A p)).isLagrangian_def _).mpr
        ⟨hiso p hp, hlag p hp⟩,
    fun h ↦ ⟨fun p hp ↦ (h p hp).isIsotropic,
      fun p hp ↦ (h p hp).toFiniteBilinearModule⟩⟩

private theorem isMetabolic_restrict_primaryComponent_of_not_dvd {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ Nat.card A) :
    (A.restrict (AddCommGroup.primaryComponent A p)).IsMetabolic := by
  have : Subsingleton (A.restrict (AddCommGroup.primaryComponent A p)) :=
    FiniteBilinearModule.subsingleton_primaryComponent_of_not_dvd hp hndvd
  exact isMetabolic_of_subsingleton _

/-- A finite quadratic module is metabolic if and only if its restriction to the `p`-primary
component is metabolic for every prime factor `p` of `|A|`. -/
theorem isMetabolic_iff_forall_primeFactors :
    A.IsMetabolic ↔
      ∀ p : (Nat.card A).primeFactors,
        (A.restrict (AddCommGroup.primaryComponent A p.val)).IsMetabolic := by
  refine ⟨fun hA p ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨H, hH⟩ := (isMetabolic_def A).mp hA
    exact ((A.restrict (AddCommGroup.primaryComponent A p.val)).isMetabolic_def).mpr
      ⟨AddSubgroup.primaryPart H p.val,
        (isLagrangian_iff_primaryPart A H).mp hH p.val (Nat.prime_of_mem_primeFactors p.property)⟩
  · have hex (p : (Nat.card A).primeFactors) :=
      ((A.restrict (AddCommGroup.primaryComponent A p.val)).isMetabolic_def).mp (h p)
    let L (p : (Nat.card A).primeFactors) := (hex p).choose
    have hL (p : (Nat.card A).primeFactors) := (hex p).choose_spec
    rw [← A.primaryDecomposition.isMetabolic_iff, isMetabolic_def]
    refine ⟨AddSubgroup.pi Set.univ L, (isLagrangian_def _ _).mpr ⟨?_, ?_⟩⟩
    · refine (isIsotropic_def _).mpr fun x hx ↦ ?_
      rw [A.primaryComponents_quadratic]
      exact Finset.sum_eq_zero fun p _ ↦
        ((isIsotropic_def _).mp (hL p).isIsotropic) (x p) (hx p (Set.mem_univ p))
    · refine ((FiniteBilinearModule.primaryComponentsIsometryPi
        A.toFiniteBilinearModule).isLagrangian_map_iff (AddSubgroup.pi Set.univ L)).mp ?_
      convert (FiniteBilinearModule.isLagrangian_pi_iff
        (fun p : (Nat.card A).primeFactors ↦
          A.toFiniteBilinearModule.restrict (AddCommGroup.primaryComponent A p.val)) L).mpr
        fun p ↦ (hL p).toFiniteBilinearModule
      ext x
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- A finite quadratic module is metabolic if and only if its restriction to the `p`-primary
component is metabolic for every prime `p`. -/
theorem isMetabolic_iff_forall_primaryComponent :
    A.IsMetabolic ↔
      ∀ p : ℕ, p.Prime → (A.restrict (AddCommGroup.primaryComponent A p)).IsMetabolic := by
  rw [isMetabolic_iff_forall_primeFactors]
  refine ⟨fun h p hp ↦ ?_, fun h p ↦ h p.val (Nat.prime_of_mem_primeFactors p.property)⟩
  by_cases hdvd : p ∣ Nat.card A
  · exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩⟩
  · exact isMetabolic_restrict_primaryComponent_of_not_dvd A hp hdvd

private noncomputable def primaryComponentsIsometryPi :
    Isometry A.primaryComponents
      (pi fun p : (Nat.card A).primeFactors ↦
        A.restrict (AddCommGroup.primaryComponent A p.val)) where
  toLinearEquiv :=
    (AddEquiv.refl (∀ p : (Nat.card A).primeFactors,
      AddCommGroup.primaryComponent A p.val)).toIntLinearEquiv
  map_app' x := by rw [pi_quadratic, primaryComponents_quadratic]; rfl

/-- **Prime-factorization of the Gauss sum.** For every finite quadratic module `A`, its Gauss sum
equals the product of the Gauss sums of its prime-primary components over the prime divisors of
`|A|`. -/
theorem gaussSum_eq_prod_primaryComponent :
    A.gaussSum =
      ∏ p : (Nat.card A).primeFactors,
        (A.restrict (AddCommGroup.primaryComponent A p.val)).gaussSum := by
  rw [← A.primaryDecomposition.gaussSum_eq, (primaryComponentsIsometryPi A).gaussSum_eq,
    gaussSum_pi]

variable {A} in
/-- **Primary additivity of the modulo-`8` Gauss-sum invariant.** For every nondegenerate finite
quadratic module `A`, its Gauss sign equals the sum of the Gauss signs of its prime-primary
components over the prime divisors of `|A|`. -/
theorem IsNondegenerate.gaussSign_eq_sum_primaryComponent (hA : A.IsNondegenerate) :
    A.gaussSign =
      ∑ p : (Nat.card A).primeFactors,
        (A.restrict (AddCommGroup.primaryComponent A p.val)).gaussSign := by
  rw [← A.primaryDecomposition.gaussSign_eq, (primaryComponentsIsometryPi A).gaussSign_eq,
    gaussSign_pi _ fun p ↦
      A.isNondegenerate_primaryComponent hA (Nat.prime_of_mem_primeFactors p.property)]

end Primary

end FiniteQuadraticModule

end TauCeti
