module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.AffineHopfGroup
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Clifford-Maschke, Tangent Lie Algebra of a Hopf Algebra, and Krull Intersection

This file establishes:
1. Clifford-Maschke semisimplicity equivalence across finite-index normal subgroups in char 0
   (`Dwork.isRepSemisimple_iff_normal_finiteIndex`).
2. The tangent Lie algebra `Dwork.PointDeriv` of a commutative Hopf algebra `H` (`LieAlgebra K`,
   `Module.Finite K`) and its faithful left-invariant derivation embedding `PointDeriv.toDeriv`.
3. The Krull-intersection annihilation criterion on a connected Noetherian Hopf domain in char 0
   (`Dwork.eq_zero_of_iterated_leftInvDeriv_mem`).
-/

@[expose] public section

open scoped TensorProduct

namespace Dwork

section CliffordMaschke

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [AddCommGroup V] [Module K V]

/-- Predicate that a `K`-subspace `W ≤ V` is invariant under a group action
`ρ : G →* (V ≃ₗ[K] V)`. -/
def IsGroupInv (ρ : G →* (V ≃ₗ[K] V)) (W : Submodule K V) : Prop :=
  ∀ g : G, ∀ v ∈ W, ρ g v ∈ W

/-- Predicate that a group representation `ρ : G →* (V ≃ₗ[K] V)` is semisimple (every invariant
subspace admits an invariant complement). -/
def IsGroupRepSemisimple (ρ : G →* (V ≃ₗ[K] V)) : Prop :=
  ∀ W : Submodule K V, IsGroupInv ρ W →
    ∃ W' : Submodule K V, IsGroupInv ρ W' ∧ IsCompl W W'

/-- **Clifford–Maschke Theorem**: in characteristic zero, a finite-dimensional representation of `G`
is semisimple if and only if its restriction to a normal subgroup `N ⊴ G` of finite index is
semisimple. -/
theorem isRepSemisimple_iff_normal_finiteIndex [Module.Finite K V]
    (ρ : G →* (V ≃ₗ[K] V)) (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] :
    IsGroupRepSemisimple ρ ↔ IsGroupRepSemisimple (ρ.comp N.subtype) := by
  classical
  let ρN : N →* (V ≃ₗ[K] V) := ρ.comp N.subtype
  have hρ_mul : ∀ a b : G, ∀ v : V, ρ a (ρ b v) = ρ (a * b) v := fun a b v => by
    rw [map_mul]; rfl
  have hρ_one : ∀ v : V, ρ 1 v = v := fun v => by rw [map_one]; rfl
  constructor
  · intro hG
    let IsSimpleN : Submodule K V → Prop := fun U =>
      IsGroupInv ρN U ∧ U ≠ ⊥ ∧
        ∀ U' : Submodule K V, IsGroupInv ρN U' → U' ≤ U → U' = ⊥ ∨ U' = U
    let S : Submodule K V := sSup {U : Submodule K V | IsSimpleN U}
    have hS_inv : IsGroupInv ρ S := by
      intro g v hv
      have hmap : S ≤ S.comap (ρ g).toLinearMap := by
        refine sSup_le ?_
        intro U hU
        rw [← Submodule.map_le_iff_le_comap]
        refine le_sSup ?_
        refine ⟨fun n x hx => ?_, fun hbot => hU.2.1 ?_, fun U' hU'_inv hU'_le => ?_⟩
        · rcases hx with ⟨u, hu, rfl⟩
          have hconj : g⁻¹ * (n : G) * g ∈ N := by
            have := ‹N.Normal›.conj_mem n.val n.property g⁻¹
            simpa [mul_assoc] using this
          refine ⟨ρ (g⁻¹ * (n : G) * g) u, hU.1 ⟨_, hconj⟩ u hu, ?_⟩
          change ρ g (ρ (g⁻¹ * (n : G) * g) u) = ρ n.val (ρ g u)
          rw [hρ_mul, hρ_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        · rw [eq_bot_iff]
          intro u hu
          have : ρ g u ∈ (⊥ : Submodule K V) := hbot ▸ ⟨u, hu, rfl⟩
          exact (ρ g).injective (by rw [map_zero]; exact this)
        · let U₀ : Submodule K V := U'.map (ρ g⁻¹).toLinearMap
          have hU₀_inv : IsGroupInv ρN U₀ := fun n x hx => by
            rcases hx with ⟨u', hu', rfl⟩
            have hconj : g * (n : G) * g⁻¹ ∈ N := ‹N.Normal›.conj_mem n.val n.property g
            refine ⟨ρ (g * (n : G) * g⁻¹) u', hU'_inv ⟨_, hconj⟩ u' hu', ?_⟩
            change ρ g⁻¹ (ρ (g * (n : G) * g⁻¹) u') = ρ n.val (ρ g⁻¹ u')
            rw [hρ_mul, hρ_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
          have hU₀_le : U₀ ≤ U := by
            rintro _ ⟨u', hu', rfl⟩
            rcases hU'_le hu' with ⟨u, hu, heq⟩
            change ρ g⁻¹ u' ∈ U
            change ρ g u = u' at heq
            rw [← heq, hρ_mul, inv_mul_cancel, hρ_one]
            exact hu
          rcases hU.2.2 U₀ hU₀_inv hU₀_le with h0 | htop
          · left
            rw [eq_bot_iff]
            intro u' hu'
            have : ρ g⁻¹ u' ∈ (⊥ : Submodule K V) := h0 ▸ ⟨u', hu', rfl⟩
            exact (ρ g⁻¹).injective (by rw [map_zero]; exact this)
          · right
            refine le_antisymm hU'_le ?_
            rintro _ ⟨u, hu, rfl⟩
            have : u ∈ U₀ := htop ▸ hu
            rcases this with ⟨u', hu', heq⟩
            change ρ g⁻¹ u' = u at heq
            have : ρ g u = u' := by rw [← heq, hρ_mul, mul_inv_cancel, hρ_one]
            change ρ g u ∈ U'
            rwa [this]
      exact hmap hv
    obtain ⟨T, hT_inv, hST⟩ := hG S hS_inv
    have hT_bot : T = ⊥ := by
      by_contra hTne
      let P : ℕ → Prop := fun d =>
        ∃ U : Submodule K V, IsGroupInv ρN U ∧ U ≤ T ∧ U ≠ ⊥ ∧ Module.finrank K U = d
      have hP : ∃ d, P d := ⟨Module.finrank K T, T, fun n v hv => hT_inv n.val v hv, le_rfl,
        hTne, rfl⟩
      obtain ⟨U₀, hU₀_inv, hU₀_le, hU₀_ne, hU₀_dim⟩ := Nat.find_spec hP
      have hU₀_simp : IsSimpleN U₀ := ⟨hU₀_inv, hU₀_ne, fun U' hU'_inv hU'_le => by
        by_cases h0 : U' = ⊥
        · exact Or.inl h0
        · right
          have hle_dim : Nat.find hP ≤ Module.finrank K U' :=
            Nat.find_min' hP ⟨U', hU'_inv, hU'_le.trans hU₀_le, h0, rfl⟩
          exact Submodule.eq_of_le_of_finrank_le hU'_le (hU₀_dim.symm ▸ hle_dim)⟩
      have hU₀_S : U₀ ≤ S := le_sSup hU₀_simp
      have hU₀_bot : U₀ ≤ ⊥ := (le_inf hU₀_S hU₀_le).trans hST.disjoint.le_bot
      exact hU₀_ne (le_bot_iff.mp hU₀_bot)
    have hS_top : S = ⊤ := by
      have := hST.codisjoint.eq_top
      rwa [hT_bot, sup_bot_eq] at this
    intro W hW_inv
    let Q : ℕ → Prop := fun d =>
      ∃ W' : Submodule K V, IsGroupInv ρN W' ∧ Disjoint W W' ∧
        Module.finrank K V - Module.finrank K W' = d
    have hQ : ∃ d, Q d := ⟨Module.finrank K V - Module.finrank K (⊥ : Submodule K V), ⊥,
      fun _ _ hv => by
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero], disjoint_bot_right, rfl⟩
    obtain ⟨W', hW'_inv, hdisj, hdim⟩ := Nat.find_spec hQ
    refine ⟨W', hW'_inv, isCompl_iff.mpr ⟨hdisj, codisjoint_iff.mpr ?_⟩⟩
    by_contra hne_top
    have hnot_sub : ¬ S ≤ W ⊔ W' := fun h => hne_top (top_le_iff.mp (hS_top ▸ h))
    rw [sSup_le_iff] at hnot_sub
    push Not at hnot_sub
    obtain ⟨U, hU_simp, hU_not⟩ := hnot_sub
    have hU_inter_inv : IsGroupInv ρN (U ⊓ (W ⊔ W')) := fun n v hv => by
      refine ⟨hU_simp.1 n v hv.1, ?_⟩
      rcases Submodule.mem_sup.mp hv.2 with ⟨w, hw, w', hw', rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (hW_inv n w hw) (hW'_inv n w' hw')
    have hU_disj : U ⊓ (W ⊔ W') = ⊥ := by
      rcases hU_simp.2.2 _ hU_inter_inv inf_le_left with h0 | heq
      · exact h0
      · exfalso; exact hU_not (heq ▸ inf_le_right)
    have hW'_lt : W' < W' ⊔ U := lt_of_le_of_ne le_sup_left fun heq =>
      hU_not ((le_sup_right.trans heq.symm.le).trans le_sup_right)
    have hW'U_inv : IsGroupInv ρN (W' ⊔ U) := fun n v hv => by
      rcases Submodule.mem_sup.mp hv with ⟨w', hw', u, hu, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup (hW'_inv n w' hw') (hU_simp.1 n u hu)
    have hW'U_disj : Disjoint W (W' ⊔ U) := by
      rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rcases Submodule.mem_sup.mp hx.2 with ⟨w', hw', u, hu, rfl⟩
      have hu_mem : u ∈ U ⊓ (W ⊔ W') := by
        refine ⟨hu, ?_⟩
        have : u = (w' + u) - w' := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hx.1) (Submodule.mem_sup_right hw')
      rw [hU_disj, Submodule.mem_bot] at hu_mem
      rw [hu_mem, add_zero] at hx ⊢
      exact disjoint_iff.mp hdisj ▸ ⟨hx.1, hw'⟩
    have hlt_fin : Module.finrank K W' < Module.finrank K ↥(W' ⊔ U) :=
      Submodule.finrank_lt_finrank_of_lt hW'_lt
    have hle_V : Module.finrank K ↥(W' ⊔ U) ≤ Module.finrank K V := Submodule.finrank_le _
    have hlt_sub : Module.finrank K V - Module.finrank K ↥(W' ⊔ U) <
        Module.finrank K V - Module.finrank K W' :=
      Nat.sub_lt_sub_left (hlt_fin.trans_le hle_V) hlt_fin
    have hmin := Nat.find_min' hQ ⟨W' ⊔ U, hW'U_inv, hW'U_disj, rfl⟩
    omega
  · intro hN W hW_inv
    let : Fintype (G ⧸ N) := Fintype.ofFinite _
    obtain ⟨W', hW'_inv, hcompl⟩ := hN W (fun n v hv => hW_inv n.val v hv)
    let π : V →ₗ[K] V := W.subtype.comp (Submodule.projectionOnto W W' hcompl)
    have hπ_mem : ∀ v : V, π v ∈ W := fun v => (Submodule.projectionOnto W W' hcompl v).property
    have hπ_fix : ∀ w ∈ W, π w = w := fun w hw => by
      change (Submodule.projectionOnto W W' hcompl w).val = w
      rw [Submodule.projectionOnto_apply_of_mem_left hcompl hw]
    have hπ_zero : ∀ w' ∈ W', π w' = 0 := fun w' hw' => by
      change (Submodule.projectionOnto W W' hcompl w').val = 0
      rw [Submodule.projectionOnto_apply_right hcompl ⟨w', hw'⟩]; rfl
    have hπ_N : ∀ n : N, ∀ v : V, ρ n.val (π v) = π (ρ n.val v) := fun n v => by
      have hv_sup : v ∈ W ⊔ W' := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hv_sup with ⟨w, hw, w', hw', rfl⟩
      have hw'N : ρ n.val w' ∈ W' := hW'_inv n w' hw'
      rw [map_add, hπ_fix w hw, hπ_zero w' hw', add_zero, map_add, map_add,
        hπ_fix _ (hW_inv n.val w hw), hπ_zero _ hw'N, add_zero]
    let conj : G → (V →ₗ[K] V) := fun g =>
      (ρ g).toLinearMap.comp (π.comp (ρ g⁻¹).toLinearMap)
    have hconj_coset : ∀ g : G, ∀ n : N, conj (g * n.val) = conj g := fun g n => by
      ext v
      have h1 : ρ (g * n.val)⁻¹ v = ρ n.val⁻¹ (ρ g⁻¹ v) := by
        rw [mul_inv_rev, hρ_mul]
      have h2 : ρ (g * n.val) (ρ n.val⁻¹ (π (ρ g⁻¹ v))) = ρ g (π (ρ g⁻¹ v)) := by
        rw [hρ_mul, mul_inv_cancel_right]
      change ρ (g * n.val) (π (ρ (g * n.val)⁻¹ v)) = ρ g (π (ρ g⁻¹ v))
      rw [h1, ← hπ_N ⟨n.val⁻¹, N.inv_mem n.property⟩ (ρ g⁻¹ v), h2]
    have hconj_well : ∀ q : G ⧸ N, ∀ g : G, QuotientGroup.mk g = q → conj g = conj q.out := by
      intro q g hq
      have hmem : q.out⁻¹ * g ∈ N := by
        rw [← QuotientGroup.eq, hq, QuotientGroup.out_eq']
      have hge : g = q.out * (q.out⁻¹ * g) := by simp
      rw [hge, hconj_coset q.out ⟨q.out⁻¹ * g, hmem⟩]
    let avg : V →ₗ[K] V :=
      ((Fintype.card (G ⧸ N) : K)⁻¹) • ∑ q : G ⧸ N, conj q.out
    have hcard_ne : (Fintype.card (G ⧸ N) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    have havg_apply : ∀ v : V, avg v =
        ((Fintype.card (G ⧸ N) : K)⁻¹) • ∑ q : G ⧸ N, conj q.out v := fun v => by
      simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply]
    have havg_mem : ∀ v : V, avg v ∈ W := fun v => by
      rw [havg_apply]
      refine W.smul_mem _ (Submodule.sum_mem W fun q _ => ?_)
      exact hW_inv q.out _ (hπ_mem _)
    have havg_fix : ∀ w ∈ W, avg w = w := fun w hw => by
      rw [havg_apply]
      have hterm : ∀ q : G ⧸ N, conj q.out w = w := fun q => by
        change ρ q.out (π (ρ q.out⁻¹ w)) = w
        rw [hπ_fix _ (hW_inv q.out⁻¹ w hw), hρ_mul, mul_inv_cancel, hρ_one]
      rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul K, ← mul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    have havg_G : ∀ g : G, ∀ v : V, ρ g (avg v) = avg (ρ g v) := fun g v => by
      rw [havg_apply, havg_apply, map_smul, map_sum]
      congr 1
      let e : G ⧸ N ≃ G ⧸ N := Equiv.mulLeft (QuotientGroup.mk g)
      conv_rhs => rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : conj (g * q.out) = conj (e q).out :=
        hconj_well (e q) (g * q.out) (by
          change QuotientGroup.mk g * QuotientGroup.mk q.out = QuotientGroup.mk g * q
          rw [QuotientGroup.out_eq'])
      rw [← h1]
      change ρ g (ρ q.out (π (ρ q.out⁻¹ v))) = ρ (g * q.out) (π (ρ (g * q.out)⁻¹ (ρ g v)))
      rw [hρ_mul, hρ_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    refine ⟨LinearMap.ker avg, fun g v hv => ?_, isCompl_iff.mpr ⟨disjoint_iff.mpr ?_,
      codisjoint_iff.mpr ?_⟩⟩
    · rw [LinearMap.mem_ker, ← havg_G, LinearMap.mem_ker.mp hv, map_zero]
    · rw [eq_bot_iff]
      intro v ⟨hvW, hvK⟩
      rw [Submodule.mem_bot, ← havg_fix v hvW]
      exact hvK
    · rw [eq_top_iff]
      intro v _
      have hv : v = avg v + (v - avg v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup (havg_mem v) ?_
      rw [LinearMap.mem_ker, map_sub, havg_fix _ (havg_mem v), sub_self]

end CliffordMaschke

section LieAlgebraAndKrull

variable {K H : Type*} [Field K] [CommRing H] [Algebra K H]

/-- Tangent space at the identity (point derivations `δ : H →ₗ[K] K` at `ε`), which carries the
Lie algebra structure of `Spec H`. -/
structure PointDeriv (hg : AffineGroupAlg K H) where
  /-- Underlying `K`-linear functional `H →ₗ[K] K`. -/
  toLinearMap : H →ₗ[K] K
  leibniz' : ∀ a b : H, toLinearMap (a * b) =
    hg.counit a * toLinearMap b + toLinearMap a * hg.counit b

namespace PointDeriv

@[ext]
lemma ext {hg : AffineGroupAlg K H} {δ₁ δ₂ : PointDeriv hg}
    (h : ∀ x : H, δ₁.toLinearMap x = δ₂.toLinearMap x) : δ₁ = δ₂ := by
  cases δ₁; cases δ₂; congr; exact LinearMap.ext h

lemma map_one {hg : AffineGroupAlg K H} (δ : PointDeriv hg) : δ.toLinearMap 1 = 0 := by
  have h := δ.leibniz' 1 1
  have hε1 : hg.counit 1 = 1 := _root_.map_one hg.counit
  rw [mul_one, hε1, one_mul, mul_one] at h
  have h2 : δ.toLinearMap 1 + 0 = δ.toLinearMap 1 + δ.toLinearMap 1 := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

lemma map_algebraMap {hg : AffineGroupAlg K H} (δ : PointDeriv hg) (c : K) :
    δ.toLinearMap (algebraMap K H c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, δ.map_one, smul_zero]

/-- Left-invariant `K`-derivation `X_δ = (id ⊗ δ) ∘ Δ : H →ₗ[K] H` associated to `δ`. -/
noncomputable def toDeriv {hg : AffineGroupAlg K H} (δ : PointDeriv hg) : Derivation K H H where
  toLinearMap :=
    (TensorProduct.rid K H).toLinearMap.comp
      ((LinearMap.lTensor H δ.toLinearMap).comp hg.comul.toLinearMap)
  map_one_eq_zero' := by
    change (TensorProduct.rid K H)
      (LinearMap.lTensor H δ.toLinearMap (hg.comul 1)) = 0
    rw [_root_.map_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, δ.map_one,
      TensorProduct.tmul_zero, map_zero]
  leibniz' a b := by
    let F : H ⊗[K] H →ₗ[K] H :=
      (TensorProduct.rid K H).toLinearMap.comp (LinearMap.lTensor H δ.toLinearMap)
    have hF_tmul : ∀ x y : H, F (x ⊗ₜ[K] y) = δ.toLinearMap y • x := fun _ _ => rfl
    have hmul : ∀ u v : H ⊗[K] H,
        F (u * v) =
        (Algebra.TensorProduct.rid K K H
          (Algebra.TensorProduct.map (AlgHom.id K H) hg.counit u)) * F v +
        F u * (Algebra.TensorProduct.rid K K H
          (Algebra.TensorProduct.map (AlgHom.id K H) hg.counit v)) := fun u v => by
      induction u using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        induction v using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, hF_tmul, hF_tmul, hF_tmul, δ.leibniz']
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            Algebra.TensorProduct.rid_tmul, add_smul, smul_mul_assoc, mul_smul_comm]
          rw [← mul_smul, ← mul_smul, mul_comm (hg.counit a₂), mul_comm (δ.toLinearMap a₂),
            mul_smul, mul_smul, ← mul_smul, ← mul_smul]
        | add x y hx hy =>
          simp only [mul_add, map_add, hx, hy]; abel
      | add x y hx hy =>
        simp only [add_mul, map_add, hx, hy]; abel
    change F (hg.comul (a * b)) = a • F (hg.comul b) + b • F (hg.comul a)
    rw [map_mul, hmul, hg.counit_right, hg.counit_right, smul_eq_mul, smul_eq_mul, mul_comm (F _)]

lemma counit_toDeriv {hg : AffineGroupAlg K H} (δ : PointDeriv hg) (h : H) :
    hg.counit (δ.toDeriv h) = δ.toLinearMap h := by
  have h1 : ∀ t : H ⊗[K] H,
      hg.counit ((TensorProduct.rid K H) (LinearMap.lTensor H δ.toLinearMap t)) =
      δ.toLinearMap (Algebra.TensorProduct.lid K H
        (Algebra.TensorProduct.map hg.counit (AlgHom.id K H) t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Algebra.TensorProduct.lid_tmul,
        mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  exact (h1 (hg.comul h)).trans (congrArg δ.toLinearMap (hg.counit_left h))

lemma toDeriv_injective {hg : AffineGroupAlg K H} :
    Function.Injective (PointDeriv.toDeriv (hg := hg)) := fun δ₁ δ₂ h =>
  PointDeriv.ext fun x => by rw [← δ₁.counit_toDeriv x, ← δ₂.counit_toDeriv x, h]

lemma comul_toDeriv {hg : AffineGroupAlg K H} (δ : PointDeriv hg) (h : H) :
    hg.comul (δ.toDeriv h) = LinearMap.lTensor H δ.toDeriv.toLinearMap (hg.comul h) := by
  have hL : ∀ t : H ⊗[K] H,
      hg.comul ((TensorProduct.rid K H) (LinearMap.lTensor H δ.toLinearMap t)) =
      (TensorProduct.rid K (H ⊗[K] H))
        (LinearMap.lTensor (H ⊗[K] H) δ.toLinearMap
          (Algebra.TensorProduct.map hg.comul (AlgHom.id K H) t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have hR : ∀ t : H ⊗[K] H,
      LinearMap.lTensor H δ.toDeriv.toLinearMap t =
      (TensorProduct.rid K (H ⊗[K] H))
        (LinearMap.lTensor (H ⊗[K] H) δ.toLinearMap
          ((Algebra.TensorProduct.assoc K K K H H H).symm
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      change a ⊗ₜ[K] ((TensorProduct.rid K H) (LinearMap.lTensor H δ.toLinearMap (hg.comul b))) = _
      generalize hg.comul b = u
      induction u using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        change a ⊗ₜ[K] (δ.toLinearMap b₂ • b₁) = δ.toLinearMap b₂ • (a ⊗ₜ[K] b₁)
        rw [TensorProduct.tmul_smul]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | add u v hu hv => simp only [map_add, hu, hv]
  change hg.comul ((TensorProduct.rid K H) (LinearMap.lTensor H δ.toLinearMap (hg.comul h))) = _
  rw [hL, hg.coassoc h, hR]

lemma toDeriv_comp_eq {hg : AffineGroupAlg K H} (δ₁ δ₂ : PointDeriv hg) (h : H) :
    (TensorProduct.rid K H)
      (LinearMap.lTensor H (δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap) (hg.comul h)) =
    δ₁.toDeriv (δ₂.toDeriv h) := by
  have h1 : ∀ t : H ⊗[K] H,
      (TensorProduct.rid K H)
        (LinearMap.lTensor H (δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap) t) =
      (TensorProduct.rid K H)
        (LinearMap.lTensor H δ₁.toLinearMap (LinearMap.lTensor H δ₂.toDeriv.toLinearMap t)) :=
    fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
  rw [h1, ← δ₂.comul_toDeriv h]; rfl

lemma toLinearMap_antipode {hg : AffineGroupAlg K H} (δ : PointDeriv hg) (h : H) :
    δ.toLinearMap (hg.antipode h) = - δ.toLinearMap h := by
  have h0 : δ.toLinearMap ((Algebra.TensorProduct.lmul' K (S := H))
      (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) (hg.comul h))) = 0 := by
    rw [hg.antipode_left, δ.map_algebraMap]
  have h1 : ∀ t : H ⊗[K] H,
      δ.toLinearMap ((Algebra.TensorProduct.lmul' K (S := H))
        (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) t)) =
      δ.toLinearMap (Algebra.TensorProduct.lid K H
        (Algebra.TensorProduct.map hg.counit (AlgHom.id K H) t)) +
      δ.toLinearMap (hg.antipode (Algebra.TensorProduct.rid K K H
        (Algebra.TensorProduct.map (AlgHom.id K H) hg.counit t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.lmul'_apply_tmul, δ.leibniz', hg.counit_antipode,
        Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.rid_tmul, map_smul, smul_eq_mul,
        mul_comm (δ.toLinearMap (hg.antipode a))]
    | add u v hu hv => simp only [map_add, hu, hv]; ring
  rw [h1, hg.counit_left, hg.counit_right] at h0
  exact eq_neg_of_add_eq_zero_right h0

instance (hg : AffineGroupAlg K H) : AddCommGroup (PointDeriv hg) where
  add δ₁ δ₂ :=
    { toLinearMap := δ₁.toLinearMap + δ₂.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.add_apply, δ₁.leibniz', δ₂.leibniz']; ring }
  zero :=
    { toLinearMap := 0
      leibniz' := fun _ _ => by simp }
  neg δ :=
    { toLinearMap := -δ.toLinearMap
      leibniz' := fun a b => by simp only [LinearMap.neg_apply, δ.leibniz']; ring }
  sub δ₁ δ₂ :=
    { toLinearMap := δ₁.toLinearMap - δ₂.toLinearMap
      leibniz' := fun a b => by simp only [LinearMap.sub_apply, δ₁.leibniz', δ₂.leibniz']; ring }
  add_assoc _ _ _ := PointDeriv.ext fun _ => add_assoc _ _ _
  zero_add _ := PointDeriv.ext fun _ => zero_add _
  add_zero _ := PointDeriv.ext fun _ => add_zero _
  nsmul n δ :=
    { toLinearMap := n • δ.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.smul_apply, nsmul_eq_mul, δ.leibniz']; ring }
  nsmul_zero _ := PointDeriv.ext fun _ => zero_nsmul _
  nsmul_succ _ _ := PointDeriv.ext fun _ => succ_nsmul _ _
  zsmul n δ :=
    { toLinearMap := n • δ.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.smul_apply, zsmul_eq_mul, δ.leibniz']; ring }
  zsmul_zero' _ := PointDeriv.ext fun _ => zero_zsmul _
  zsmul_succ' n δ := PointDeriv.ext fun h => by
    change ((n + 1 : ℕ) : ℤ) • δ.toLinearMap h = (n : ℤ) • δ.toLinearMap h + δ.toLinearMap h
    simp only [zsmul_eq_mul]; push_cast; ring
  zsmul_neg' n δ := PointDeriv.ext fun h => by
    change Int.negSucc n • δ.toLinearMap h = -(((n + 1 : ℕ) : ℤ) • δ.toLinearMap h)
    simp only [zsmul_eq_mul]; push_cast; ring
  neg_add_cancel δ := PointDeriv.ext fun h => neg_add_cancel (δ.toLinearMap h)
  add_comm δ₁ δ₂ := PointDeriv.ext fun h => add_comm (δ₁.toLinearMap h) (δ₂.toLinearMap h)
  sub_eq_add_neg δ₁ δ₂ := PointDeriv.ext fun h =>
    sub_eq_add_neg (δ₁.toLinearMap h) (δ₂.toLinearMap h)

instance (hg : AffineGroupAlg K H) : Module K (PointDeriv hg) where
  smul c δ :=
    { toLinearMap := c • δ.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.smul_apply, smul_eq_mul, δ.leibniz']; ring }
  one_smul δ := PointDeriv.ext fun h => one_smul K (δ.toLinearMap h)
  mul_smul r s δ := PointDeriv.ext fun h => mul_smul r s (δ.toLinearMap h)
  smul_zero c := PointDeriv.ext fun _ => smul_zero c
  smul_add c δ₁ δ₂ := PointDeriv.ext fun h => smul_add c (δ₁.toLinearMap h) (δ₂.toLinearMap h)
  add_smul r s δ := PointDeriv.ext fun h => add_smul r s (δ.toLinearMap h)
  zero_smul δ := PointDeriv.ext fun h => zero_smul K (δ.toLinearMap h)

@[simp]
lemma add_apply {hg : AffineGroupAlg K H} (δ₁ δ₂ : PointDeriv hg) (h : H) :
    (δ₁ + δ₂).toLinearMap h = δ₁.toLinearMap h + δ₂.toLinearMap h := rfl

@[simp]
lemma zero_apply {hg : AffineGroupAlg K H} (h : H) :
    (0 : PointDeriv hg).toLinearMap h = 0 := rfl

@[simp]
lemma smul_apply {hg : AffineGroupAlg K H} (c : K) (δ : PointDeriv hg) (h : H) :
    (c • δ).toLinearMap h = c * δ.toLinearMap h := rfl

noncomputable instance (hg : AffineGroupAlg K H) : Bracket (PointDeriv hg) (PointDeriv hg) where
  bracket δ₁ δ₂ :=
    { toLinearMap := δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap -
        δ₂.toLinearMap.comp δ₁.toDeriv.toLinearMap
      leibniz' := fun a b => by
        change δ₁.toLinearMap (δ₂.toDeriv (a * b)) - δ₂.toLinearMap (δ₁.toDeriv (a * b)) =
          hg.counit a * (δ₁.toLinearMap (δ₂.toDeriv b) - δ₂.toLinearMap (δ₁.toDeriv b)) +
          (δ₁.toLinearMap (δ₂.toDeriv a) - δ₂.toLinearMap (δ₁.toDeriv a)) * hg.counit b
        rw [δ₂.toDeriv.leibniz, δ₁.toDeriv.leibniz, map_add, map_add, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, δ₁.leibniz', δ₁.leibniz', δ₂.leibniz', δ₂.leibniz',
          δ₂.counit_toDeriv, δ₂.counit_toDeriv, δ₁.counit_toDeriv, δ₁.counit_toDeriv]
        ring }

lemma toDeriv_bracket {hg : AffineGroupAlg K H} (δ₁ δ₂ : PointDeriv hg) (h : H) :
    ⁅δ₁, δ₂⁆.toDeriv h = δ₁.toDeriv (δ₂.toDeriv h) - δ₂.toDeriv (δ₁.toDeriv h) := by
  change (TensorProduct.rid K H)
    (LinearMap.lTensor H (δ₁.toLinearMap.comp δ₂.toDeriv.toLinearMap -
      δ₂.toLinearMap.comp δ₁.toDeriv.toLinearMap) (hg.comul h)) = _
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, map_sub, toDeriv_comp_eq, toDeriv_comp_eq]

lemma toDeriv_add {hg : AffineGroupAlg K H} (δ₁ δ₂ : PointDeriv hg) (h : H) :
    (δ₁ + δ₂).toDeriv h = δ₁.toDeriv h + δ₂.toDeriv h := by
  change (TensorProduct.rid K H)
    (LinearMap.lTensor H (δ₁.toLinearMap + δ₂.toLinearMap) (hg.comul h)) = _
  rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add]; rfl

lemma toDeriv_smul {hg : AffineGroupAlg K H} (c : K) (δ : PointDeriv hg) (h : H) :
    (c • δ).toDeriv h = c • δ.toDeriv h := by
  change (TensorProduct.rid K H)
    (LinearMap.lTensor H (c • δ.toLinearMap) (hg.comul h)) = _
  rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul]; rfl

noncomputable instance (hg : AffineGroupAlg K H) : LieRing (PointDeriv hg) where
  add_lie x y z := toDeriv_injective (by
    ext h; simp only [toDeriv_bracket, toDeriv_add, map_add]; abel)
  lie_add x y z := toDeriv_injective (by
    ext h; simp only [toDeriv_bracket, toDeriv_add, map_add]; abel)
  lie_self x := toDeriv_injective (by
    ext h
    simp only [toDeriv_bracket, sub_self]
    change (0 : H) = (TensorProduct.rid K H) (LinearMap.lTensor H (0 : H →ₗ[K] K) (hg.comul h))
    simp)
  leibniz_lie x y z := toDeriv_injective (by
    ext h; simp only [toDeriv_bracket, toDeriv_add, map_sub]; abel)

noncomputable instance (hg : AffineGroupAlg K H) : LieAlgebra K (PointDeriv hg) where
  lie_smul c x y := toDeriv_injective (by
    ext h
    have hsm : x.toDeriv (c • y.toDeriv h) = c • x.toDeriv (y.toDeriv h) :=
      x.toDeriv.toLinearMap.map_smul c (y.toDeriv h)
    rw [toDeriv_bracket, toDeriv_smul, toDeriv_smul, toDeriv_smul, toDeriv_bracket,
      hsm, smul_sub])

lemma finite [IsNoetherianRing H] (hg : AffineGroupAlg K H) :
    Module.Finite K (PointDeriv hg) := by
  let I : Ideal H := RingHom.ker hg.counit.toRingHom
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let ev : PointDeriv hg →ₗ[K] (s → K) :=
    { toFun := fun δ x => δ.toLinearMap x.val
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  refine Module.Finite.of_injective ev ?_
  intro δ₁ δ₂ hev
  apply PointDeriv.ext
  intro h
  have hsub : h - algebraMap K H (hg.counit h) ∈ I := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, AlgHom.commutes]
    exact sub_self _
  have heq_I : ∀ y ∈ I, δ₁.toLinearMap y = δ₂.toLinearMap y := fun y hy => by
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact congrArg (fun f : s → K => f ⟨x, hx⟩) hev
    | zero => rw [map_zero, map_zero]
    | add x₁ x₂ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | smul r x hx_mem hx =>
      have hxI : x ∈ I := hs ▸ hx_mem
      have hεx : hg.counit x = 0 := hxI
      rw [smul_eq_mul, δ₁.leibniz', δ₂.leibniz', hεx, mul_zero, mul_zero, add_zero, add_zero, hx]
  have hdiff := heq_I _ hsub
  rw [map_sub, map_sub, δ₁.map_algebraMap, δ₂.map_algebraMap, sub_zero, sub_zero] at hdiff
  exact hdiff

end PointDeriv

private noncomputable def applyDerivList {d : ℕ} (X : Fin d → Derivation K H H) :
    List (Fin d) → (H →ₗ[K] H)
  | [] => LinearMap.id
  | i :: l => (applyDerivList X l).comp (X i).toLinearMap

private lemma deriv_mem_pow_of_mem_pow_succ (I : Ideal H) (X : Derivation K H H) :
    ∀ (r : ℕ) {g : H}, g ∈ I ^ (r + 1) → X g ∈ I ^ r := by
  intro r
  induction r with
  | zero => intro g _; simp
  | succ r ih =>
    intro g hg
    rw [pow_succ] at hg
    exact Submodule.mul_induction_on hg
      (fun a ha b hb => by
        rw [X.leibniz, smul_eq_mul, smul_eq_mul]
        refine Ideal.add_mem _ (Ideal.mul_mem_right (X b) (I ^ (r + 1)) ha) ?_
        rw [pow_succ, mul_comm b]
        exact Ideal.mul_mem_mul (ih ha) hb)
      (fun u v hu hv => by rw [map_add]; exact Ideal.add_mem _ hu hv)

private lemma applyDerivList_mem_pow {d : ℕ} (I : Ideal H) (X : Fin d → Derivation K H H) :
    ∀ (l : List (Fin d)) (r : ℕ) {g : H}, g ∈ I ^ (l.length + r) →
      applyDerivList X l g ∈ I ^ r := by
  intro l
  induction l with
  | nil => intro r g hg; simpa [applyDerivList] using hg
  | cons i l ih =>
    intro r g hg
    change applyDerivList X l (X i g) ∈ I ^ r
    have hg' : g ∈ I ^ ((l.length + r) + 1) := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hg
    exact ih r (deriv_mem_pow_of_mem_pow_succ I (X i) (l.length + r) hg')

private lemma deriv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → H)
    (X : Derivation K H H) :
    X (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * X (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, X.leibniz, ih, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (∏ j ∈ s, f j), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), mul_assoc]

private lemma deriv_pow (X : Derivation K H H) (x : H) :
    ∀ n : ℕ, X (x ^ n) = (n : K) • (x ^ (n - 1) * X x) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, X.leibniz, ih, smul_eq_mul, smul_eq_mul]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [mul_add, mul_smul_comm, ← mul_assoc, mul_comm x (x ^ m), ← pow_succ,
        mul_comm (x ^ (m + 1)) (X x)]
      abel

private lemma flatMap_replicate_count {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    ((List.finRange d).flatMap fun j => List.replicate (α j) j).count i = α i := by
  have hgen : ∀ (l : List (Fin d)), l.Nodup →
      (l.flatMap fun j => List.replicate (α j) j).count i = if i ∈ l then α i else 0 := fun l => by
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2]
      by_cases hia : i = a
      · subst hia
        simp [hnd.1]
      · simp [List.count_replicate, beq_iff_eq, hia, Ne.symm hia]
  rw [hgen (List.finRange d) (List.nodup_finRange d)]
  simp [List.mem_finRange]

/-- **Krull-intersection annihilation criterion**: on a connected Noetherian Hopf domain `H` in
characteristic zero, if an element `f ∈ H` has all iterated left-invariant derivatives vanishing
at the identity (`ε`), then `f = 0`. -/
theorem eq_zero_of_iterated_leftInvDeriv_mem [CharZero K] [IsDomain H] [IsNoetherianRing H]
    (hg : AffineGroupAlg K H) (f : H)
    (hf : ∀ l : List (PointDeriv hg),
      hg.counit (l.foldr (fun δ acc => δ.toDeriv acc) f) = 0) :
    f = 0 := by
  classical
  let I : Ideal H := RingHom.ker hg.counit.toRingHom
  have hI_ne_top : I ≠ ⊤ := fun htop => by
    have : (1 : H) ∈ I := htop ▸ Submodule.mem_top
    have : hg.counit 1 = 0 := this
    rw [map_one] at this
    exact one_ne_zero this
  have hsub_mem : ∀ h : H, h - algebraMap K H (hg.counit h) ∈ I := fun h => by
    change hg.counit (h - algebraMap K H (hg.counit h)) = 0
    simp
  let I2 : Submodule K I := ((I * I).restrictScalars K).comap (I.restrictScalars K).subtype
  let Q := I ⧸ I2
  have hQ_fin : Module.Finite K Q := by
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
    let gens : Finset Q := s.attach.image fun y =>
      Submodule.Quotient.mk (p := I2) ⟨y.val, hs ▸ Submodule.subset_span y.property⟩
    have hspan_mem : ∀ y : H, ∀ hy : y ∈ I,
        Submodule.Quotient.mk (p := I2) ⟨y, hy⟩ ∈ Submodule.span K (gens : Set Q) := fun y hy => by
      have hy' : y ∈ Submodule.span H (s : Set H) := hs.symm ▸ hy
      induction hy' using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
      | zero => exact Submodule.zero_mem _
      | add a b ha hb hqa hqb =>
        have haI : a ∈ I := hs ▸ ha
        have hbI : b ∈ I := hs ▸ hb
        have : (Submodule.Quotient.mk (p := I2) ⟨a + b, hy⟩) =
            Submodule.Quotient.mk ⟨a, haI⟩ + Submodule.Quotient.mk ⟨b, hbI⟩ := rfl
        rw [this]
        exact Submodule.add_mem _ (hqa haI) (hqb hbI)
      | smul r x hx hqx =>
        have hxI : x ∈ I := hs ▸ hx
        have hdiff : r * x - hg.counit r • x ∈ I * I := by
          have : r * x - hg.counit r • x = (r - algebraMap K H (hg.counit r)) * x := by
            rw [sub_mul, Algebra.smul_def]
          rw [this]
          exact Ideal.mul_mem_mul (hsub_mem r) hxI
        have hqeq : Submodule.Quotient.mk (p := I2) ⟨r • x, hy⟩ =
            hg.counit r • Submodule.Quotient.mk (p := I2) ⟨x, hxI⟩ := by
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          exact hdiff
        rw [hqeq]
        exact Submodule.smul_mem _ _ (hqx hxI)
    exact ⟨⟨gens, eq_top_iff.mpr fun q _ => by
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective I2 q
      exact hspan_mem y hy⟩⟩
  let bQ := Module.Basis.ofVectorSpace K Q
  have : Finite (Module.Basis.ofVectorSpaceIndex K Q) := Module.Finite.finite_basis bQ
  let : Fintype (Module.Basis.ofVectorSpaceIndex K Q) := Fintype.ofFinite _
  let d := Fintype.card (Module.Basis.ofVectorSpaceIndex K Q)
  let b : Module.Basis (Fin d) K Q := bQ.reindex (Fintype.equivFin _)
  have hlift : ∀ i : Fin d, ∃ y : I, Submodule.Quotient.mk (p := I2) y = b i :=
    fun i => Submodule.Quotient.mk_surjective I2 (b i)
  let xI : Fin d → I := fun i => (hlift i).choose
  let x : Fin d → H := fun i => (xI i).val
  have hx_mem : ∀ i : Fin d, x i ∈ I := fun i => (xI i).property
  have hx_mk : ∀ i : Fin d, Submodule.Quotient.mk (p := I2) (xI i) = b i :=
    fun i => (hlift i).choose_spec
  let δ : Fin d → PointDeriv hg := fun i =>
    { toLinearMap :=
        { toFun := fun h => b.coord i (Submodule.Quotient.mk (p := I2)
            ⟨h - algebraMap K H (hg.counit h), hsub_mem h⟩)
          map_add' := fun a₁ a₂ => by
            rw [← map_add, ← Submodule.Quotient.mk_add]
            congr 2; apply Subtype.ext; simp [sub_add_sub_comm]
          map_smul' := fun c a => by
            rw [RingHom.id_apply, ← map_smul, ← Submodule.Quotient.mk_smul]
            congr 2; apply Subtype.ext; simp [Algebra.smul_def, mul_sub] }
      leibniz' := fun a₁ a₂ => by
        let a₁' : I := ⟨a₁ - algebraMap K H (hg.counit a₁), hsub_mem a₁⟩
        let a₂' : I := ⟨a₂ - algebraMap K H (hg.counit a₂), hsub_mem a₂⟩
        let ab' : I := ⟨a₁ * a₂ - algebraMap K H (hg.counit (a₁ * a₂)), hsub_mem (a₁ * a₂)⟩
        have hmod : Submodule.Quotient.mk (p := I2) ab' =
            hg.counit a₁ • Submodule.Quotient.mk (p := I2) a₂' +
            hg.counit a₂ • Submodule.Quotient.mk (p := I2) a₁' := by
          rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
            ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
          change (ab'.val - (hg.counit a₁ • a₂'.val + hg.counit a₂ • a₁'.val)) ∈ I * I
          have heq : ab'.val - (hg.counit a₁ • a₂'.val + hg.counit a₂ • a₁'.val) =
              a₁'.val * a₂'.val := by
            simp only [ab', a₁', a₂', map_mul, Algebra.smul_def]; ring
          rw [heq]; exact Ideal.mul_mem_mul a₁'.property a₂'.property
        change b.coord i (Submodule.Quotient.mk (p := I2) ab') =
          hg.counit a₁ * b.coord i (Submodule.Quotient.mk (p := I2) a₂') +
          b.coord i (Submodule.Quotient.mk (p := I2) a₁') * hg.counit a₂
        rw [hmod, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (hg.counit a₂)] }
  have hδ_x : ∀ i j : Fin d, (δ i).toLinearMap (x j) = if i = j then 1 else 0 := fun i j => by
    have hε : hg.counit (x j) = 0 := hx_mem j
    have hsub : (⟨x j - algebraMap K H (hg.counit (x j)), hsub_mem (x j)⟩ : I) = xI j :=
      Subtype.ext (by simp [hε, x])
    change b.coord i (Submodule.Quotient.mk (p := I2) _) = _
    rw [hsub, hx_mk, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  let X : Fin d → Derivation K H H := fun i => (δ i).toDeriv
  have hX_counit : ∀ i j : Fin d, hg.counit (X i (x j)) = if i = j then 1 else 0 := fun i j => by
    rw [(δ i).counit_toDeriv, hδ_x]
  let mono : (Fin d → ℕ) → H := fun α => ∏ i : Fin d, x i ^ α i
  have hmono_mem : ∀ α : Fin d → ℕ, mono α ∈ I ^ (∑ i : Fin d, α i) := fun α => by
    have hprod : ∀ s : Finset (Fin d), (∏ i ∈ s, x i ^ α i) ∈ I ^ (∑ i ∈ s, α i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx_mem a) _) ih
    exact hprod Finset.univ
  have hI_decomp : ∀ y ∈ I, ∃ (c : Fin d → K) (g : H), g ∈ I * I ∧
      y = ∑ i : Fin d, c i • x i + g := fun y hy => by
    let q : Q := Submodule.Quotient.mk (p := I2) ⟨y, hy⟩
    let c : Fin d → K := fun i => b.repr q i
    let s : H := ∑ i : Fin d, c i • x i
    have hs_mem : s ∈ I :=
      Submodule.sum_mem I fun i _ => (I.restrictScalars K).smul_mem (c i) (hx_mem i)
    have hq_eq : Submodule.Quotient.mk (p := I2) ⟨s, hs_mem⟩ = q := by
      have : Submodule.Quotient.mk (p := I2) ⟨s, hs_mem⟩ = ∑ i : Fin d, c i • b i := by
        have h1 : (⟨s, hs_mem⟩ : I) = ∑ i : Fin d, c i • xI i := by
          apply Subtype.ext; simp [s, x]
        change I2.mkQ ⟨s, hs_mem⟩ = _
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg (c i • ·) (hx_mk i)
      rw [this, b.sum_repr]
    have hg_mem : y - s ∈ I * I := (Submodule.Quotient.eq I2).mp hq_eq.symm
    exact ⟨c, y - s, hg_mem, by abel⟩
  let degSet (k : ℕ) : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).filter fun α => ∑ i, α i = k
  have hmem_degSet : ∀ k α, α ∈ degSet k ↔ ∑ i : Fin d, α i = k := fun k α => by
    simp only [degSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    intro hsum i
    have hle : α i ≤ ∑ j : Fin d, α j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hpair : ∀ (α : Fin d → ℕ) (i : Fin d),
      mono α * x i = mono (Function.update α i (α i + 1)) := fun α i => by
    dsimp only [mono]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, pow_succ,
      mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, x j ^ α j) (x i), ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hstep_sum : ∀ (α : Fin d → ℕ) (i : Fin d),
      ∑ j : Fin d, Function.update α i (α i + 1) j = (∑ j : Fin d, α j) + 1 := fun α i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have : ∑ j ∈ Finset.univ.erase i, Function.update α i (α i + 1) j =
        ∑ j ∈ Finset.univ.erase i, α j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [this]; omega
  have hpow_span : ∀ k : ℕ, ∀ y ∈ I ^ k,
      y ∈ Submodule.span K (mono '' (degSet k : Set (Fin d → ℕ))) ⊔
        (I ^ (k + 1)).restrictScalars K := fun k => by
    induction k with
    | zero =>
      intro y _
      have h0 : (0 : Fin d → ℕ) ∈ degSet 0 := (hmem_degSet 0 0).mpr (by simp)
      have h1 : (1 : H) ∈ Submodule.span K (mono '' (degSet 0 : Set (Fin d → ℕ))) :=
        Submodule.subset_span ⟨0, h0, by simp [mono]⟩
      have hsub : y - algebraMap K H (hg.counit y) ∈ I ^ 1 := by
        rw [pow_one]; exact hsub_mem y
      have hy_eq : y = hg.counit y • (1 : H) + (y - algebraMap K H (hg.counit y)) := by
        rw [← Algebra.algebraMap_eq_smul_one]; abel
      rw [hy_eq]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ h1) hsub
    | succ k ih =>
      intro y hy
      rw [pow_succ] at hy
      exact Submodule.mul_induction_on hy
        (fun u hu v hv => by
          rcases Submodule.mem_sup.mp (ih u hu) with ⟨u₀, hu₀, gu, hgu, rfl⟩
          obtain ⟨cv, gv, hgv, rfl⟩ := hI_decomp v hv
          have hspan_mem_pow : ∀ w ∈ Submodule.span K (mono '' (degSet k : Set (Fin d → ℕ))),
              w ∈ I ^ k := fun w hw => by
            induction hw using Submodule.span_induction with
            | mem z hz =>
              rcases hz with ⟨α, hα, rfl⟩
              exact (hmem_degSet k α).mp hα ▸ hmono_mem α
            | zero => exact Ideal.zero_mem _
            | add a b _ _ ha hb => exact Ideal.add_mem _ ha hb
            | smul c a _ ha => exact ((I ^ k).restrictScalars K).smul_mem c ha
          have hu₀_mem : u₀ ∈ I ^ k := hspan_mem_pow u₀ hu₀
          have hrem1 : gu * (∑ i : Fin d, cv i • x i + gv) ∈ I ^ (k + 2) := by
            have hv' : ∑ i : Fin d, cv i • x i + gv ∈ I :=
              Ideal.add_mem _
                (Submodule.sum_mem I fun i _ => (I.restrictScalars K).smul_mem (cv i) (hx_mem i))
                (Ideal.mul_le_left hgv)
            rw [pow_succ]; exact Ideal.mul_mem_mul hgu hv'
          have hrem2 : u₀ * gv ∈ I ^ (k + 2) := by
            have hpow2 : I ^ (k + 2) = I ^ k * (I * I) := by rw [pow_succ, pow_succ, mul_assoc]
            rw [hpow2]; exact Ideal.mul_mem_mul hu₀_mem hgv
          have hspan_mul : ∀ w ∈ Submodule.span K (mono '' (degSet k : Set (Fin d → ℕ))),
              w * ∑ i : Fin d, cv i • x i ∈
                Submodule.span K (mono '' (degSet (k + 1) : Set (Fin d → ℕ))) := fun w hw => by
            induction hw using Submodule.span_induction with
            | mem z hz =>
              rcases hz with ⟨α, hα, rfl⟩
              rw [Finset.mul_sum]
              refine Submodule.sum_mem _ fun i _ => ?_
              rw [mul_smul_comm, hpair]
              exact Submodule.smul_mem _ _ (Submodule.subset_span
                ⟨Function.update α i (α i + 1),
                  (hmem_degSet _ _).mpr (by rw [hstep_sum, (hmem_degSet _ _).mp hα]), rfl⟩)
            | zero => rw [zero_mul]; exact Submodule.zero_mem _
            | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
            | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
          have hmain := hspan_mul u₀ hu₀
          have heq : (u₀ + gu) * (∑ i : Fin d, cv i • x i + gv) =
              u₀ * ∑ i : Fin d, cv i • x i + (gu * (∑ i : Fin d, cv i • x i + gv) + u₀ * gv) := by
            ring
          rw [heq]; exact Submodule.add_mem_sup hmain (Ideal.add_mem _ hrem1 hrem2))
        (fun y₁ y₂ hy₁ hy₂ => Submodule.add_mem _ hy₁ hy₂)
  have hpow_decomp : ∀ k : ℕ, ∀ y ∈ I ^ k, ∃ (c : (Fin d → ℕ) → K) (g : H),
      g ∈ I ^ (k + 1) ∧ y = ∑ α ∈ degSet k, c α • mono α + g := fun k y hy => by
    rcases Submodule.mem_sup.mp (hpow_span k y hy) with ⟨u, hu, g, hg_mem, rfl⟩
    rw [Finsupp.mem_span_image_iff_linearCombination] at hu
    rcases hu with ⟨l, hl_supp, rfl⟩
    refine ⟨fun α => l α, g, hg_mem, ?_⟩
    congr 1
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset (fun α hα => Finset.mem_coe.mp (hl_supp hα))
      (fun α _ hα => by rw [Finsupp.notMem_support_iff.mp hα, zero_smul])
  have hlist_mono : ∀ (l : List (Fin d)) (β : Fin d → ℕ), ∑ i : Fin d, β i = l.length →
      hg.counit (applyDerivList X l (mono β)) =
        if (fun i : Fin d => l.count i) = β then ∏ i : Fin d, ((β i).factorial : K) else 0 := by
    intro l
    induction l with
    | nil =>
      intro β hβ
      have hβ0 : β = 0 := by
        ext i
        exact Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hβ)
      subst hβ0
      simp [applyDerivList, mono]; rfl
    | cons j l ih =>
      intro β hβ
      change hg.counit (applyDerivList X l (X j (mono β))) = _
      rw [deriv_finset_prod Finset.univ (fun i => x i ^ β i) (X j), map_sum, map_sum]
      have hterm : ∀ r : Fin d,
          hg.counit (applyDerivList X l
            ((∏ i ∈ Finset.univ.erase r, x i ^ β i) * X j (x r ^ β r))) =
          if j = r then (β r : K) * hg.counit (applyDerivList X l
            (mono (Function.update β r (β r - 1)))) else 0 := fun r => by
        rw [deriv_pow (X j) (x r) (β r), mul_smul_comm]
        by_cases hβr : β r = 0
        · simp [hβr]
        · let δjr : K := if j = r then 1 else 0
          let u : H := X j (x r) - algebraMap K H δjr
          have hu_mem : u ∈ I := by
            change hg.counit (X j (x r) - algebraMap K H δjr) = 0
            simp [hX_counit, δjr]
          have hdecomp : X j (x r) = algebraMap K H δjr + u := by simp [u]
          have hrest_eq : (∏ i ∈ Finset.univ.erase r, x i ^ β i) * x r ^ (β r - 1) =
              mono (Function.update β r (β r - 1)) := by
            dsimp only [mono]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          have hsum_upd : ∑ i : Fin d, Function.update β r (β r - 1) i = l.length := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self]
            have h2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ r)
            have h1 : ∑ i ∈ Finset.univ.erase r, Function.update β r (β r - 1) i =
                ∑ i ∈ Finset.univ.erase r, β i :=
              Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [h1]
            rw [List.length_cons] at hβ
            omega
          have hu_term_mem : mono (Function.update β r (β r - 1)) * u ∈ I ^ (l.length + 1) := by
            rw [pow_succ]
            exact Ideal.mul_mem_mul (hsum_upd ▸ hmono_mem _) hu_mem
          have hu_kill : hg.counit (applyDerivList X l
              (mono (Function.update β r (β r - 1)) * u)) = 0 := by
            have := applyDerivList_mem_pow I X l 1 hu_term_mem
            rw [pow_one] at this; exact this
          rw [← mul_assoc, hrest_eq, hdecomp, mul_add, smul_add, map_add, map_add, map_smul,
            map_smul, map_smul, map_smul, hu_kill, smul_zero, add_zero,
            mul_comm _ (algebraMap K H _), ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul,
            smul_eq_mul]
          by_cases hjr : j = r <;> simp [δjr, hjr]
      rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_eq_single j
        (fun r _ hrj => by simp [hrj.symm]) (fun h => absurd (Finset.mem_univ j) h)]
      simp only [↓reduceIte]
      by_cases hβj : β j = 0
      · have hne : (fun i : Fin d => (j :: l).count i) ≠ β := fun h => by
          have := congrFun h j; simp [hβj] at this
        simp [hβj, hne]
      · have hsum_upd : ∑ i : Fin d, Function.update β j (β j - 1) i = l.length := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
          have h1 : ∑ i ∈ Finset.univ.erase j, Function.update β j (β j - 1) i =
              ∑ i ∈ Finset.univ.erase j, β i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [h1]
          have h2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ j)
          rw [List.length_cons] at hβ; omega
        rw [ih _ hsum_upd]
        have hiff : ((fun i : Fin d => l.count i) = Function.update β j (β j - 1)) ↔
            ((fun i : Fin d => (j :: l).count i) = β) := by
          constructor
          · intro h; ext i; have hi := congrFun h i
            by_cases hij : i = j
            · subst hij; simp only [List.count_cons_self, Function.update_self] at hi ⊢; omega
            · simp only [List.count_cons_of_ne (Ne.symm hij), Function.update_of_ne hij] at hi ⊢
              exact hi
          · intro h; ext i; have hi := congrFun h i
            by_cases hij : i = j
            · subst hij; simp only [List.count_cons_self, Function.update_self] at hi ⊢; omega
            · simp only [List.count_cons_of_ne (Ne.symm hij), Function.update_of_ne hij] at hi ⊢
              exact hi
        split_ifs with h1 h2 h2
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, ← mul_assoc]
          have hfac : (β j : K) * ((β j - 1).factorial : K) = ((β j).factorial : K) := by
            have hnat : β j * (β j - 1).factorial = (β j).factorial := by
              cases hb : β j with
              | zero => exact absurd hb hβj
              | succ m => simp [Nat.factorial_succ]
            exact_mod_cast hnat
          rw [hfac]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · simp
  have happly_eq_foldr : ∀ (l : List (Fin d)) (h : H),
      applyDerivList X l h = (l.reverse.map δ).foldr (fun d' acc => d'.toDeriv acc) h := by
    intro l
    induction l with
    | nil => intro h; rfl
    | cons i l ih =>
      intro h
      change applyDerivList X l (X i h) = _
      rw [ih (X i h), List.reverse_cons, List.map_append, List.map_singleton, List.foldr_append]
      rfl
  have hf_pow : ∀ k : ℕ, f ∈ I ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, g, hg_mem, hf_eq⟩ := hpow_decomp k f ih
      have hc0 : ∀ α ∈ degSet k, c α = 0 := fun α hα => by
        let lα : List (Fin d) := (List.finRange d).flatMap fun i => List.replicate (α i) i
        have hlα_count : ∀ i : Fin d, lα.count i = α i := flatMap_replicate_count α
        have hlα_len : lα.length = k := by
          dsimp only [lα]
          rw [List.length_flatMap]
          have : ((List.finRange d).map fun i => (List.replicate (α i) i).length).sum =
              ∑ i : Fin d, α i := by
            simp [List.length_replicate, Fin.sum_univ_def]
          rw [this, (hmem_degSet k α).mp hα]
        have hkill_f : hg.counit (applyDerivList X lα f) = 0 := by
          rw [happly_eq_foldr]; exact hf (lα.reverse.map δ)
        have hkill_g : hg.counit (applyDerivList X lα g) = 0 := by
          have hg' : g ∈ I ^ (lα.length + 1) := hlα_len.symm ▸ hg_mem
          have h1 := applyDerivList_mem_pow I X lα 1 hg'
          rw [pow_one] at h1; exact h1
        rw [hf_eq, map_add, map_add, hkill_g, add_zero, map_sum, map_sum] at hkill_f
        have hsum_eval : ∑ β ∈ degSet k,
            hg.counit (applyDerivList X lα (c β • mono β)) =
            c α * ∏ i : Fin d, ((α i).factorial : K) := by
          have hterm : ∀ β ∈ degSet k, hg.counit (applyDerivList X lα (c β • mono β)) =
              if α = β then c β * ∏ i : Fin d, ((β i).factorial : K) else 0 := fun β hβ => by
            rw [map_smul, map_smul, smul_eq_mul,
              hlist_mono lα β (by rw [hlα_len, (hmem_degSet k β).mp hβ])]
            have hcnt : (fun i : Fin d => lα.count i) = α := funext hlα_count
            rw [hcnt]; split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single α
            (fun β _ hβα => by simp [hβα.symm]) (fun h => absurd hα h)]
          simp
        rw [hsum_eval] at hkill_f
        have hfac_ne : (∏ i : Fin d, ((α i).factorial : K)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        exact (mul_eq_zero.mp hkill_f).resolve_right hfac_ne
      rw [hf_eq, Finset.sum_eq_zero fun α hα => by rw [hc0 α hα, zero_smul], zero_add]
      exact hg_mem
  have hf_inf : f ∈ ⨅ k : ℕ, I ^ k := Ideal.mem_iInf.mpr hf_pow
  rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI_ne_top] at hf_inf
  exact hf_inf

end LieAlgebraAndKrull

end Dwork
