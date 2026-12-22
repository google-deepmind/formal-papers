module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth

import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.GruenbergResidual
import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.MalcevPolycyclic
import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.FinitePSplitting
import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.VerbalStaircase
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Complete Proof of the Segal–Stroud Verbal Ellipticity Theorem

This module proves the **Segal–Stroud Verbal Ellipticity Theorem** (Stroud 1966; Roman'kov 1982;
Segal 2009, Prop. 1.2.4 & Ch. 4): every word `w : FreeGroup (Fin n)` has finite verbal width in
every virtually polycyclic group `G`, completely under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`).

## Proof Architecture

1. **Noetherian reduction** (`exists_verbalWidth_of_isVirtuallyPolycyclic`): By the maximal
   condition on normal subgroups of virtually polycyclic groups
   (`exists_maximal_of_isVirtuallyPolycyclic`), pass to a minimal counterexample `G` in which
   `¬ HasFinWidth G w` while every proper quotient `G / K` (`K ◁ G, K ≠ ⊥`) satisfies
   `HasFinWidth (G / K) w`. In particular, `G` has no nontrivial finite normal subgroup, and no
   nontrivial normal subgroup `K ≤ w(G)` has uniformly bounded `w`-width.
2. **Mal'cev structure**: Extract normal subgroups `F ≤ H ◁ G` (`[G : H] < ∞`, `H` polycyclic, `F`
   torsion-free f.g. nilpotent Fitting subgroup of `H`, `[H, H] ≤ F`, `H / F` torsion-free
   abelian). Deduce `w(G) ∩ Z(F) ≠ ⊥`.
3. **Fitting marginality (`F ≤ w*(G)`)**: Apply `PaperLib.staircase_contradiction` together with
   polynomial normal forms on `F` (`NilpotentPolynomial`).
4. **Good-prime splitting & `w(G) ∩ H ≤ F`**: Using `exists_good_prime_splitting` and Gruenberg's
   residual `p`-finiteness (`gruenberg_exists_char_pgroup_quotient`), show `w(G) ∩ H` is nilpotent
   of class at most `max R 1`, hence contained in the Fitting subgroup `F`.
5. **Finite-index marginality (`H ≤ w*(G)`)**: Using the uniform central-cyclic rank `R` of
   `Cbar = Dbar ∩ Hbar` across all finite `p`-quotients `G / N` (`N ≤ F`) and the staircase lemma,
   deduce `H ≤ w*(G)`.
6. **Schur–Zassenhaus contradiction**: Separate a nontrivial element `z ∈ w(G) ∩ Z(F)` first in a
   finite `p`-quotient `G / N` (`N ≤ F`) and then inside `Cbar / K_C`; the resulting finite normal
   `p`-subgroup `P = Cbar / K_C ◁ E = Dbar / Kbar` has coprime index and is marginal for `w`, so a
   Schur–Zassenhaus complement `T` contains `w(E)`, forcing `z ∈ K_C`, contradiction.

## Main declarations

* `PaperLib.exists_verbalWidth_of_isVirtuallyPolycyclic`: Segal–Stroud verbal ellipticity for every
  virtually polycyclic group `G` in universe `u` and every word `w : FreeGroup (Fin n)`.

## References

* D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series 361,
  Cambridge Univ. Press, 2009, Prop. 1.2.4 & Ch. 4.
* P. W. Stroud, *Topics in the Theory of Verbal Subgroups*, Ph.D. thesis, Cambridge Univ., 1966.
* V. A. Roman'kov, *Width of verbal subgroups in solvable groups*, Algebra and Logic **21**
  (1982), 41–49.
-/

public section

open scoped commutatorElement

namespace PaperLib

section MainProof

private lemma lowerCentralSeries_eq_bot_of_centralCyclicSeries {H : Type*} [Group H] {r : ℕ}
    (C : CentralCyclicSeries H r) : Subgroup.lowerCentralSeries (⊤ : Subgroup H) r = ⊥ := by
  have hle : ∀ t : ℕ, t ≤ r →
      Subgroup.lowerCentralSeries (⊤ : Subgroup H) t ≤ C.sub ⟨r - t, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Subgroup.lowerCentralSeries_zero]
      have htop : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
      rw [htop, C.top_eq]
    | succ t ih =>
      intro ht
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro a ha b _
      have ha' := ih (by omega) ha
      let j : Fin r := ⟨r - (t + 1), by omega⟩
      have hjs : j.succ = ⟨r - t, by omega⟩ := by ext; simp [j]; omega
      exact C.central j a (hjs.symm ▸ ha') b
  have hbot : (⟨r - r, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp
  exact eq_bot_iff.mpr ((hle r le_rfl).trans (by rw [hbot, C.bot_eq]))

private lemma char_in_normal_is_normal' {G : Type*} [Group G] {F : Subgroup G} [F.Normal]
    (K : Subgroup F) [K.Characteristic] : (K.map F.subtype).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  let e : F ≃* F :=
    { toFun := fun a ↦ ⟨g * a.val * g⁻¹, ‹F.Normal›.conj_mem a.val a.property g⟩
      invFun := fun a ↦
        ⟨g⁻¹ * a.val * g, by simpa using ‹F.Normal›.conj_mem a.val a.property g⁻¹⟩
      left_inv := fun a ↦ Subtype.ext (by group)
      right_inv := fun a ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hy' : e y ∈ K := by
    have hfix := Subgroup.Characteristic.fixed (‹K.Characteristic›) e⁻¹
    have : e⁻¹ (e y) ∈ K := by simpa using hy
    exact (congrArg (fun S : Subgroup F ↦ e y ∈ S) hfix).mp this
  exact ⟨e y, hy', rfl⟩

private lemma exists_ne_one_of_ne_bot {G : Type*} [Group G] {K : Subgroup G} (hK : K ≠ ⊥) :
    ∃ x ∈ K, x ≠ 1 := by
  by_contra h
  push Not at h
  exact hK (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (h x hx))

/-- Core proof on a minimal counterexample: if `G` is virtually polycyclic, `¬ HasFinWidth G w`,
and every proper quotient `G ⧸ K` (`K ◁ G`, `K ≠ ⊥`) has `HasFinWidth (G ⧸ K) w`, then `False`. -/
private lemma false_of_minimal_counterexample {G : Type*} [Group G] [Group.IsVirtuallyPolycyclic G]
    {n : ℕ} {w : FreeGroup (Fin n)} (hnot : ¬ HasFinWidth G w)
    (hprop : ∀ (K : Subgroup G) [K.Normal], K ≠ ⊥ → HasFinWidth (G ⧸ K) w) : False := by
  classical
  let W : Subgroup G := Group.verbalSubgroup G {w}
  have hW_norm : W.Normal := inferInstance
  -- Consequence A (Minimality): No nontrivial K ◁ G with K ≤ W has bounded w-width.
  have hmin : ∀ K : Subgroup G, K.Normal → K ≤ W →
      (∃ M : ℕ, ∀ x ∈ K, InWidth G w M x) → K = ⊥ := by
    intro K hKn hKW hKb
    by_contra hne
    have hQ := hprop K hne
    have hinf : K ⊓ W = K := inf_eq_left.mpr hKW
    exact hnot (hasFinWidth_of_quotient_and_bounded_normal K hQ (hinf.symm ▸ hKb))
  -- Consequence B: G has no nontrivial finite normal subgroups.
  have hnoFin : ∀ K : Subgroup G, K.Normal → Finite K → K = ⊥ := by
    intro K hKn hKfin
    by_contra hne
    have hQ := hprop K hne
    have hfinInf : Finite (K ⊓ W : Subgroup G) :=
      Finite.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
    exact hnot (hasFinWidth_of_quotient_and_bounded_normal K hQ
      (bounded_width_of_finite_subgroup (K ⊓ W) inf_le_right))
  -- Step 2: Mal'cev structure F ≤ H ◁ G!
  obtain ⟨H, F, hH_n, hF_n, hH_fi, hH_poly, hFH, hF_fg, hF_nil, hF_tf, hC_H_F, hcommH, hHF_tf,
      hF_max⟩ := exists_malcev_nilpotent_by_abelian_of_isVirtuallyPolycyclic hnoFin
  -- Step 2b: W ⊓ Z(F) ≠ ⊥!
  let A : Subgroup G := (Subgroup.center F).map F.subtype
  have hA_norm : A.Normal := char_in_normal_is_normal' (Subgroup.center F)
  have hWA_ne : W ⊓ A ≠ ⊥ := by
    have hWF_ne : W ⊓ F ≠ ⊥ := by
      intro hWF_bot
      have hWH_le_F : W ⊓ H ≤ F := by
        intro x ⟨hxW, hxH⟩
        refine hC_H_F x hxH fun y hyF ↦ ?_
        rw [← commutatorElement_eq_one_iff_mul_comm]
        have hcW : ⁅x, y⁆ ∈ W := by
          have : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
          rw [this]
          exact W.mul_mem hxW (hW_norm.conj_mem x⁻¹ (W.inv_mem hxW) y)
        have hcF : ⁅x, y⁆ ∈ F := by
          rw [commutatorElement_def]
          exact F.mul_mem (hF_n.conj_mem y hyF x) (F.inv_mem hyF)
        have hmem : ⁅x, y⁆ ∈ W ⊓ F := ⟨hcW, hcF⟩
        rwa [hWF_bot, Subgroup.mem_bot] at hmem
      have hWH_bot : W ⊓ H = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
        have hmem : x ∈ W ⊓ F := ⟨hx.1, hWH_le_F hx⟩
        rwa [hWF_bot, Subgroup.mem_bot] at hmem
      have hW_fin : Finite W := by
        have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
        let φ : W → G ⧸ H := fun x ↦ QuotientGroup.mk x.val
        have hφ : Function.Injective φ := fun a b h ↦ by
          have hdiff : a.val⁻¹ * b.val ∈ H := QuotientGroup.eq.mp h
          have hdiffW : a.val⁻¹ * b.val ∈ W := W.mul_mem (W.inv_mem a.property) b.property
          have h1 : a.val⁻¹ * b.val ∈ W ⊓ H := ⟨hdiffW, hdiff⟩
          rw [hWH_bot, Subgroup.mem_bot] at h1
          exact Subtype.ext (inv_mul_eq_one.mp h1)
        exact Finite.of_injective φ hφ
      have hW_bot : W = ⊥ := hnoFin W hW_norm hW_fin
      refine hnot ⟨0, fun x hx ↦ ?_⟩
      change x ∈ W at hx
      rw [hW_bot, Subgroup.mem_bot] at hx
      rw [hx]
      exact inWidth_one w
    -- Since W ⊓ F ◁ F is nontrivial in nilpotent F, it meets Z(F) nontrivially!
    let K_F : Subgroup F := (W ⊓ F).subgroupOf F
    have hKF_norm : K_F.Normal := Subgroup.normal_subgroupOf
    have hKF_ne : K_F ≠ ⊥ := fun hbot ↦ hWF_ne (eq_bot_iff.mpr fun x hx ↦ by
      have h1 : (⟨x, hx.2⟩ : F) ∈ K_F := hx
      rw [hbot, Subgroup.mem_bot] at h1
      exact congrArg Subtype.val h1)
    obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent' (G := F)
    have hex_i : ∃ i : ℕ, K_F ⊓ Subgroup.upperCentralSeries F i ≠ ⊥ :=
      ⟨c, by rwa [hc, inf_top_eq]⟩
    let i_min := Nat.find hex_i
    have hi_ne : K_F ⊓ Subgroup.upperCentralSeries F i_min ≠ ⊥ := Nat.find_spec hex_i
    have hi_pos : 0 < i_min := by
      by_contra h0
      have : i_min = 0 := by omega
      rw [this, Subgroup.upperCentralSeries_zero, inf_bot_eq] at hi_ne
      exact hi_ne rfl
    have hi_prev : K_F ⊓ Subgroup.upperCentralSeries F (i_min - 1) = ⊥ := by
      by_contra hne
      exact Nat.find_min hex_i (show i_min - 1 < i_min by omega) hne
    obtain ⟨x, hx, hx_ne⟩ := exists_ne_one_of_ne_bot hi_ne
    have hxZ : x ∈ Subgroup.center F := by
      rw [Subgroup.mem_center_iff]
      intro y
      rw [← commutatorElement_eq_one_iff_mul_comm]
      have hc1 : ⁅y, x⁆ ∈ K_F := by
        rw [commutatorElement_def]
        exact K_F.mul_mem (hKF_norm.conj_mem x hx.1 y) (K_F.inv_mem hx.1)
      have hc2 : ⁅y, x⁆ ∈ Subgroup.upperCentralSeries F (i_min - 1) := by
        have hsucc : (i_min - 1) + 1 = i_min := by omega
        have hx' : x ∈ Subgroup.upperCentralSeries F ((i_min - 1) + 1) := hsucc.symm ▸ hx.2
        have h := Subgroup.mem_upperCentralSeries_succ_iff.mp hx' y
        have hinv : ⁅y, x⁆ = ⁅x, y⁆⁻¹ := by simp only [commutatorElement_def]; group
        rw [hinv]; exact (Subgroup.upperCentralSeries F (i_min - 1)).inv_mem h
      have hmem : ⁅y, x⁆ ∈ K_F ⊓ Subgroup.upperCentralSeries F (i_min - 1) := ⟨hc1, hc2⟩
      rwa [hi_prev, Subgroup.mem_bot] at hmem
    intro hbot
    have hmem : x.val ∈ W ⊓ A := ⟨hx.1.1, ⟨x, hxZ, rfl⟩⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hx_ne (Subtype.ext hmem)
  -- Step 3: F ≤ w*(G) (every z ∈ F is marginal for w)!
  have hF_marg : ∀ z ∈ F, IsMarginal G w z := by
    intro z hzF g i
    by_contra hne
    let f : ℤ → G := fun m ↦
      FreeGroup.evalWord w (Function.update g i (z ^ m * g i)) * (FreeGroup.evalWord w g)⁻¹
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 ≠ 1 := fun h1 ↦ hne (eq_of_mul_inv_eq_one (by simpa [f] using h1))
    have hfW : ∀ m : ℤ, InWidth G w 2 (f m) := fun m ↦
      inWidth_mul (inWidth_evalWord w _) (inWidth_inv (inWidth_evalWord w _))
    obtain ⟨y₀, hy₀⟩ := evalWord_shift_wordProd F w hzF g i
    have hfF : ∀ m : ℤ, f m ∈ F := fun m ↦ by
      rw [show f m = (List.ofFn fun j ↦ (y₀ j).val ^ m).prod from hy₀ m]
      refine Subgroup.list_prod_mem F fun a ha ↦ ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact F.zpow_mem (y₀ j).property m
    obtain ⟨rF, C_F, _, _⟩ := exists_centralCyclicSeries_through (H := F) ⊥
    have hfD : ∀ k : ℤ, (groupDelta^[centralWordFullDeltaBound rF (FreeGroup.toWord w).length]
        fun m ↦ f (k * m)) = fun _ ↦ 1 := by
      intro k
      obtain ⟨yk, hyk⟩ := evalWord_shift_wordProd F w (F.zpow_mem hzF k) g i
      have hfun : (fun m : ℤ ↦ f (k * m)) =
          fun m ↦ F.subtype
            (List.ofFn fun j : Fin (FreeGroup.toWord w).length ↦ yk j ^ m).prod := by
        funext m
        have hkm : f (k * m) = FreeGroup.evalWord w (Function.update g i ((z ^ k) ^ m * g i)) *
            (FreeGroup.evalWord w g)⁻¹ := by simp [f, zpow_mul]
        rw [hkm, hyk m, map_list_prod, List.map_ofFn]
        rfl
      rw [hfun]
      have hmap := map_groupDelta_iterate F.subtype
        (fun m ↦ (List.ofFn fun j : Fin (FreeGroup.toWord w).length ↦ yk j ^ m).prod)
        (centralWordFullDeltaBound rF (FreeGroup.toWord w).length)
      rw [← hmap, centralCyclicSeries_wordProd_delta_eq_one_full C_F yk]
      funext _; simp
    exact staircase_contradiction F hF_tf hmin f hfF hf0 hf1 hfW hfD
  -- Step 4: Uniform good-prime splitting and W ⊓ H ≤ F!
  obtain ⟨p, R, hpFact, hsplit⟩ := exists_good_prime_splitting H F hFH hF_tf hcommH hHF_tf
  have hF_no_p' : HasNoPPrimeTorsion p F := hasNoPPrimeTorsion_of_torsionFree hF_tf
  have hWH_le_F : W ⊓ H ≤ F := by
    have hWH_nil : Group.IsNilpotent (W ⊓ H : Subgroup G) := by
      rw [Subgroup.nilpotent_iff_lowerCentralSeries]
      refine ⟨max R 1, eq_bot_iff.mpr fun x hx ↦ ?_⟩
      rw [Subgroup.mem_bot]
      have hxF : x.val ∈ F := by
        have hle1 : Subgroup.lowerCentralSeries (⊤ : Subgroup (W ⊓ H : Subgroup G)) (max R 1) ≤
            Subgroup.lowerCentralSeries (⊤ : Subgroup (W ⊓ H : Subgroup G)) 1 :=
          Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup (W ⊓ H : Subgroup G))
            (le_max_right R 1)
        have hx1 := hle1 hx
        have hmap1 : (Subgroup.lowerCentralSeries (⊤ : Subgroup (W ⊓ H : Subgroup G)) 1).map
            (Subgroup.inclusion (inf_le_right : W ⊓ H ≤ H)) ≤ commutator H := by
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
            Subgroup.map_commutator, commutator_def]
          exact Subgroup.commutator_mono le_top le_top
        exact hcommH (hmap1 ⟨x, hx1, rfl⟩)
      by_contra hxne
      have hxF_ne : (⟨x.val, hxF⟩ : F) ≠ 1 :=
        fun h1 ↦ hxne (Subtype.ext (congrArg (Subtype.val : F → G) h1))
      obtain ⟨N_F, hNF_char, hNF_fi, hxNF, hNF_p⟩ :=
        gruenberg_exists_char_pgroup_quotient hF_no_p' hxF_ne
      let N : Subgroup G := N_F.map F.subtype
      have hN_norm : N.Normal := char_in_normal_is_normal' N_F
      have hN_le_F : N ≤ F := by rintro _ ⟨a, _, rfl⟩; exact a.property
      have hN_sub : N.subgroupOf F = N_F := by
        ext a
        simp only [Subgroup.mem_subgroupOf, N, Subgroup.mem_map, Subgroup.coe_subtype,
          Subtype.val_inj, exists_eq_right]
      let eFN : (F ⧸ N_F) ≃* (F ⧸ N.subgroupOf F) :=
        QuotientGroup.quotientMulEquivOfEq hN_sub.symm
      have hFN_fin : Finite (F ⧸ N.subgroupOf F) := by
        have : Finite (F ⧸ N_F) := Subgroup.finite_quotient_of_finiteIndex
        exact Finite.of_equiv _ eFN.toEquiv
      have hFN_p : IsPGroup p (F ⧸ N.subgroupOf F) := fun q ↦ by
        obtain ⟨q₀, rfl⟩ := eFN.surjective q
        obtain ⟨k, hk⟩ := hNF_p q₀
        exact ⟨k, by rw [← map_pow, hk, map_one]⟩
      let π := QuotientGroup.mk' N
      obtain ⟨Dbar, Cbar, hDbar_sup, hCbar_eq, _, _, _, ⟨S_Cbar⟩⟩ :=
        hsplit N hN_le_F hFN_fin hFN_p
      have hFbar_norm : (F.map π).Normal := hF_n.map π (QuotientGroup.mk'_surjective N)
      have hFbar_marg : ∀ z ∈ F.map π, IsMarginal (G ⧸ N) w z := by
        rintro _ ⟨a, ha, rfl⟩
        exact isMarginal_map π (QuotientGroup.mk'_surjective N) (hF_marg a ha)
      have hWbar_le_Dbar : W.map π ≤ Dbar := by
        rw [Group.map_verbalSubgroup_of_surjective π (QuotientGroup.mk'_surjective N)]
        exact (verbalSubgroup_le_of_sup_marginal hDbar_sup hFbar_marg).trans (by
          rintro _ ⟨a, _, rfl⟩; exact a.property)
      have hWH_map_le : (W ⊓ H).map π ≤ Cbar := by
        rw [hCbar_eq]
        exact le_inf ((Subgroup.map_mono inf_le_left).trans hWbar_le_Dbar)
          (Subgroup.map_mono inf_le_right)
      let ψ : (W ⊓ H : Subgroup G) →* Cbar :=
        { toFun := fun a ↦ ⟨π a.val, hWH_map_le ⟨a.val, a.property, rfl⟩⟩
          map_one' := Subtype.ext (map_one π)
          map_mul' := fun a b ↦ Subtype.ext (map_mul π a.val b.val) }
      have hmap_lcs : ∀ t : ℕ,
          (Subgroup.lowerCentralSeries (⊤ : Subgroup (W ⊓ H : Subgroup G)) t).map ψ ≤
          Subgroup.lowerCentralSeries (⊤ : Subgroup Cbar) t := by
        intro t
        rw [Subgroup.map_lowerCentralSeries]
        exact Subgroup.lowerCentralSeries_mono t le_top
      have hψx_in : ψ x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup Cbar) R :=
        Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup Cbar) (le_max_left R 1)
          (hmap_lcs (max R 1) ⟨x, hx, rfl⟩)
      rw [lowerCentralSeries_eq_bot_of_centralCyclicSeries S_Cbar, Subgroup.mem_bot] at hψx_in
      have hπx1 : π x.val = 1 := congrArg Subtype.val hψx_in
      have hxN : x.val ∈ N := (QuotientGroup.eq_one_iff x.val).mp hπx1
      exact hxNF (hN_sub ▸ hxN)
    have hWH_norm : (W ⊓ H).Normal := inferInstance
    exact hF_max (W ⊓ H) hWH_norm inf_le_right hWH_nil
  -- Step 5: H ≤ w*(G) (every h₀ ∈ H is marginal for w)!
  have hH_marg : ∀ h₀ ∈ H, IsMarginal G w h₀ := by
    intro h₀ hh₀ g i
    by_contra hne
    let f : ℤ → G := fun m ↦
      FreeGroup.evalWord w (Function.update g i (h₀ ^ m * g i)) * (FreeGroup.evalWord w g)⁻¹
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 ≠ 1 := fun h1 ↦ hne (eq_of_mul_inv_eq_one (by simpa [f] using h1))
    have hfW : ∀ m : ℤ, InWidth G w 2 (f m) := fun m ↦
      inWidth_mul (inWidth_evalWord w _) (inWidth_inv (inWidth_evalWord w _))
    obtain ⟨yH, hyH⟩ := evalWord_shift_wordProd H w hh₀ g i
    have hfF : ∀ m : ℤ, f m ∈ F := fun m ↦ by
      have hmH : f m ∈ H := by
        rw [show f m = (List.ofFn fun j ↦ (yH j).val ^ m).prod from hyH m]
        refine Subgroup.list_prod_mem H fun a ha ↦ ?_
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact H.zpow_mem (yH j).property m
      exact hWH_le_F ⟨inWidth_mem_verbalSubgroup (hfW m), hmH⟩
    have hfD : ∀ k : ℤ, (groupDelta^[centralWordFullDeltaBound R (FreeGroup.toWord w).length]
        fun m ↦ f (k * m)) = fun _ ↦ 1 := by
      intro k
      funext z₀
      set D_R := centralWordFullDeltaBound R (FreeGroup.toWord w).length
      have hvalF : (groupDelta^[D_R] fun m ↦ f (k * m)) z₀ ∈ F := by
        have hfn : (fun m : ℤ ↦ f (k * m)) =
            fun m ↦ F.subtype ⟨f (k * m), hfF (k * m)⟩ := rfl
        rw [hfn, ← map_groupDelta_iterate F.subtype]
        exact ((groupDelta^[D_R] fun m ↦ (⟨f (k * m), hfF (k * m)⟩ : F)) z₀).property
      by_contra hval_ne
      have hvalF_ne : (⟨(groupDelta^[D_R] fun m ↦ f (k * m)) z₀, hvalF⟩ : F) ≠ 1 :=
        fun h1 ↦ hval_ne (congrArg Subtype.val h1)
      obtain ⟨N_F, hNF_char, hNF_fi, hvalNF, hNF_p⟩ :=
        gruenberg_exists_char_pgroup_quotient hF_no_p' hvalF_ne
      let N : Subgroup G := N_F.map F.subtype
      have hN_norm : N.Normal := char_in_normal_is_normal' N_F
      have hN_le_F : N ≤ F := by rintro _ ⟨a, _, rfl⟩; exact a.property
      have hN_sub : N.subgroupOf F = N_F := by
        ext a
        simp only [Subgroup.mem_subgroupOf, N, Subgroup.mem_map, Subgroup.coe_subtype,
          Subtype.val_inj, exists_eq_right]
      let eFN : (F ⧸ N_F) ≃* (F ⧸ N.subgroupOf F) :=
        QuotientGroup.quotientMulEquivOfEq hN_sub.symm
      have hFN_fin : Finite (F ⧸ N.subgroupOf F) := by
        have : Finite (F ⧸ N_F) := Subgroup.finite_quotient_of_finiteIndex
        exact Finite.of_equiv _ eFN.toEquiv
      have hFN_p : IsPGroup p (F ⧸ N.subgroupOf F) := fun q ↦ by
        obtain ⟨q₀, rfl⟩ := eFN.surjective q
        obtain ⟨t, ht⟩ := hNF_p q₀
        exact ⟨t, by rw [← map_pow, ht, map_one]⟩
      let π := QuotientGroup.mk' N
      obtain ⟨Dbar, Cbar, hDbar_sup, hCbar_eq, _, _, _, ⟨S_Cbar⟩⟩ :=
        hsplit N hN_le_F hFN_fin hFN_p
      have hFbar_norm : (F.map π).Normal := hF_n.map π (QuotientGroup.mk'_surjective N)
      have hFbar_marg : ∀ z ∈ F.map π, IsMarginal (G ⧸ N) w z := by
        rintro _ ⟨a, ha, rfl⟩
        exact isMarginal_map π (QuotientGroup.mk'_surjective N) (hF_marg a ha)
      -- Factor π(g j) = d j * fg j (d j ∈ Dbar, fg j ∈ Fbar) and π(h₀^k) = c₀ * f₀ (c₀ ∈ Cbar).
      have hfac_DF : ∀ x : G ⧸ N, ∃ d : Dbar, ∃ f' ∈ F.map π, d.val * f' = x := fun x ↦ by
        have hx : x ∈ Dbar ⊔ F.map π := hDbar_sup.symm ▸ Subgroup.mem_top _
        have hle : Dbar ⊔ F.map π ≤
            { carrier := {t | ∃ d ∈ Dbar, ∃ f' ∈ F.map π, d * f' = t}
              one_mem' := ⟨1, Dbar.one_mem, 1, (F.map π).one_mem, mul_one 1⟩
              mul_mem' := by
                rintro _ _ ⟨d₁, hd₁, f₁, hf₁, rfl⟩ ⟨d₂, hd₂, f₂, hf₂, rfl⟩
                refine ⟨d₁ * d₂, Dbar.mul_mem hd₁ hd₂, (d₂⁻¹ * f₁ * d₂) * f₂,
                  (F.map π).mul_mem
                    (by simpa using hFbar_norm.conj_mem f₁ hf₁ d₂⁻¹) hf₂, ?_⟩
                group
              inv_mem' := by
                rintro _ ⟨d, hd, f', hf', rfl⟩
                exact ⟨d⁻¹, Dbar.inv_mem hd, d * f'⁻¹ * d⁻¹,
                  hFbar_norm.conj_mem f'⁻¹ ((F.map π).inv_mem hf') d, by group⟩ } := by
          refine sup_le ?_ ?_
          · intro d hd; exact ⟨d, hd, 1, (F.map π).one_mem, mul_one d⟩
          · intro f' hf'; exact ⟨1, Dbar.one_mem, f', hf', one_mul f'⟩
        obtain ⟨d, hd, f', hf', hEq⟩ := hle hx
        exact ⟨⟨d, hd⟩, f', hf', hEq⟩
      choose d fg hfg hdfg using fun j : Fin n ↦ hfac_DF (π (g j))
      obtain ⟨c₀D, f₀, hf₀F, hcf₀⟩ := hfac_DF (π (h₀ ^ k))
      have hc₀_in_C : c₀D.val ∈ Cbar := by
        rw [hCbar_eq]
        refine ⟨c₀D.property, ?_⟩
        have h1 : c₀D.val = π (h₀ ^ k) * f₀⁻¹ := by rw [← hcf₀]; group
        rw [h1]
        exact (H.map π).mul_mem ⟨h₀ ^ k, H.zpow_mem hh₀ k, rfl⟩
          ((H.map π).inv_mem (Subgroup.map_mono hFH hf₀F))
      -- Express π (f (k * m)) inside Dbar as a word shift by c₀D ^ m.
      have hπf : ∀ m : ℤ, π (f (k * m)) =
          Dbar.subtype (FreeGroup.evalWord w (Function.update d i (c₀D ^ m * d i)) *
            (FreeGroup.evalWord w d)⁻¹) := fun m ↦ by
        have h1 : π (f (k * m)) =
            FreeGroup.evalWord w (Function.update (fun j ↦ π (g j)) i
              ((π (h₀ ^ k)) ^ m * π (g i))) *
            (FreeGroup.evalWord w (fun j ↦ π (g j)))⁻¹ := by
          simp only [f, map_mul, map_inv, FreeGroup.map_evalWord]
          congr 2
          funext j
          by_cases hji : j = i
          · subst hji; simp [zpow_mul]
          · simp [hji]
        rw [h1]
        have hev_base : FreeGroup.evalWord w (fun j ↦ π (g j)) =
            FreeGroup.evalWord w (fun j ↦ (d j).val) := by
          have hg' : (fun j ↦ π (g j)) = fun j ↦ (d j).val * fg j :=
            funext fun j ↦ (hdfg j).symm
          rw [hg', evalWord_eq_of_marginal_mul_right hFbar_marg (fun j ↦ (d j).val) fg hfg]
        have hpow_fac : ∃ fm ∈ F.map π, (π (h₀ ^ k)) ^ m = c₀D.val ^ m * fm := by
          have hq : QuotientGroup.mk (s := F.map π) (π (h₀ ^ k)) =
              QuotientGroup.mk c₀D.val := by
            rw [QuotientGroup.eq]
            have : (π (h₀ ^ k))⁻¹ * c₀D.val = f₀⁻¹ := by rw [← hcf₀]; group
            rw [this]; exact (F.map π).inv_mem hf₀F
          have hqm : QuotientGroup.mk (s := F.map π) ((π (h₀ ^ k)) ^ m) =
              QuotientGroup.mk (c₀D.val ^ m) := by
            rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, hq]
          have hdiff : (c₀D.val ^ m)⁻¹ * (π (h₀ ^ k)) ^ m ∈ F.map π :=
            QuotientGroup.eq.mp hqm.symm
          exact ⟨(c₀D.val ^ m)⁻¹ * (π (h₀ ^ k)) ^ m, hdiff, by group⟩
        obtain ⟨fm, hfm, hpow_eq⟩ := hpow_fac
        have hev_shift : FreeGroup.evalWord w (Function.update (fun j ↦ π (g j)) i
              ((π (h₀ ^ k)) ^ m * π (g i))) =
            FreeGroup.evalWord w
              (Function.update (fun j ↦ (d j).val) i (c₀D.val ^ m * (d i).val)) := by
          let f_upd : Fin n → G ⧸ N :=
            Function.update fg i ((d i).val⁻¹ * fm * (d i).val * fg i)
          have hf_upd : ∀ j, f_upd j ∈ F.map π := fun j ↦ by
            by_cases hji : j = i
            · subst hji
              simp only [f_upd, Function.update_self]
              exact (F.map π).mul_mem
                (by simpa using hFbar_norm.conj_mem fm hfm (d j).val⁻¹) (hfg j)
            · simp only [f_upd, Function.update_of_ne hji]; exact hfg j
          have hfun_eq : Function.update (fun j ↦ π (g j)) i ((π (h₀ ^ k)) ^ m * π (g i)) =
              fun j ↦
                Function.update (fun j ↦ (d j).val) i (c₀D.val ^ m * (d i).val) j * f_upd j := by
            funext j
            by_cases hji : j = i
            · subst hji
              simp only [f_upd, Function.update_self, hpow_eq, ← hdfg j]
              group
            · simp only [f_upd, Function.update_of_ne hji, hdfg j]
          rw [hfun_eq, evalWord_eq_of_marginal_mul_right hFbar_marg _ f_upd hf_upd]
        rw [hev_base, hev_shift, map_mul, map_inv, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
        congr 2
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      -- Cbar.subgroupOf Dbar is normal in Dbar (since Cbar = Dbar ⊓ Hbar and Hbar ◁ Gbar)!
      have hC_in_D_norm : (Cbar.subgroupOf Dbar).Normal := by
        have hHbar_n : (H.map π).Normal := hH_n.map π (QuotientGroup.mk'_surjective N)
        refine ⟨fun a ha g' ↦ ?_⟩
        change (g' * a * g'⁻¹).val ∈ Cbar
        rw [hCbar_eq] at ha ⊢
        exact ⟨(g' * a * g'⁻¹).property, hHbar_n.conj_mem a.val ha.2 g'.val⟩
      obtain ⟨yC, hyC⟩ := evalWord_shift_wordProd (Cbar.subgroupOf Dbar) w hc₀_in_C d i
      let yCbar : Fin (FreeGroup.toWord w).length → Cbar :=
        fun j ↦ ⟨(yC j).val.val, (yC j).property⟩
      have hπf_eq : (fun m : ℤ ↦ π (f (k * m))) =
          fun m ↦ Cbar.subtype (List.ofFn fun j ↦ yCbar j ^ m).prod := by
        funext m
        rw [hπf m, hyC m, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
        rfl
      have hπ_zero : π ((groupDelta^[D_R] fun m ↦ f (k * m)) z₀) = 1 := by
        have h1 := congrFun (map_groupDelta_iterate π (fun m ↦ f (k * m)) D_R) z₀
        rw [h1, hπf_eq]
        have h2 := congrFun (map_groupDelta_iterate Cbar.subtype
          (fun m ↦ (List.ofFn fun j ↦ yCbar j ^ m).prod) D_R) z₀
        rw [← h2, centralCyclicSeries_wordProd_delta_eq_one_full S_Cbar yCbar]
        simp
      have hmemN : (groupDelta^[D_R] fun m ↦ f (k * m)) z₀ ∈ N :=
        (QuotientGroup.eq_one_iff _).mp hπ_zero
      exact hvalNF (hN_sub ▸ hmemN)
    exact staircase_contradiction F hF_tf hmin f hfF hf0 hf1 hfW hfD
  -- Step 6: Final contradiction via Schur–Zassenhaus on Dbar / Kbar!
  obtain ⟨z, ⟨hzW, hzA⟩, hz_ne⟩ := exists_ne_one_of_ne_bot hWA_ne
  have hzF : z ∈ F := by obtain ⟨a, _, rfl⟩ := hzA; exact a.property
  have hzF_ne : (⟨z, hzF⟩ : F) ≠ 1 := fun h1 ↦ hz_ne (congrArg Subtype.val h1)
  obtain ⟨N_F, hNF_char, hNF_fi, hzNF, hNF_p⟩ :=
    gruenberg_exists_char_pgroup_quotient hF_no_p' hzF_ne
  let N : Subgroup G := N_F.map F.subtype
  have hN_norm : N.Normal := char_in_normal_is_normal' N_F
  have hN_le_F : N ≤ F := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hN_sub : N.subgroupOf F = N_F := by
    ext a
    simp only [Subgroup.mem_subgroupOf, N, Subgroup.mem_map, Subgroup.coe_subtype,
      Subtype.val_inj, exists_eq_right]
  let eFN : (F ⧸ N_F) ≃* (F ⧸ N.subgroupOf F) :=
    QuotientGroup.quotientMulEquivOfEq hN_sub.symm
  have hFN_fin : Finite (F ⧸ N.subgroupOf F) := by
    have : Finite (F ⧸ N_F) := Subgroup.finite_quotient_of_finiteIndex
    exact Finite.of_equiv _ eFN.toEquiv
  have hFN_p : IsPGroup p (F ⧸ N.subgroupOf F) := fun q ↦ by
    obtain ⟨q₀, rfl⟩ := eFN.surjective q
    obtain ⟨t, ht⟩ := hNF_p q₀
    exact ⟨t, by rw [← map_pow, ht, map_one]⟩
  let π := QuotientGroup.mk' N
  obtain ⟨Dbar, Cbar, hDbar_sup, hCbar_eq, hCbar_fi, hCbar_cop, hCbar_no_p', ⟨S_Cbar⟩⟩ :=
    hsplit N hN_le_F hFN_fin hFN_p
  have hFbar_norm : (F.map π).Normal := hF_n.map π (QuotientGroup.mk'_surjective N)
  have hFbar_marg : ∀ y ∈ F.map π, IsMarginal (G ⧸ N) w y := by
    rintro _ ⟨a, ha, rfl⟩
    exact isMarginal_map π (QuotientGroup.mk'_surjective N) (hF_marg a ha)
  have hWbar_le_DbarW : W.map π ≤ (Group.verbalSubgroup Dbar {w}).map Dbar.subtype := by
    rw [Group.map_verbalSubgroup_of_surjective π (QuotientGroup.mk'_surjective N)]
    exact verbalSubgroup_le_of_sup_marginal hDbar_sup hFbar_marg
  have hπz_DbarW : ∃ zD : Dbar, zD ∈ Group.verbalSubgroup Dbar {w} ∧ zD.val = π z := by
    obtain ⟨zD, hzDW, hzDeq⟩ := hWbar_le_DbarW ⟨z, hzW, rfl⟩
    exact ⟨zD, hzDW, hzDeq⟩
  obtain ⟨zD, hzDW, hzDeq⟩ := hπz_DbarW
  have hπz_Cbar : π z ∈ Cbar := by
    rw [hCbar_eq]
    exact ⟨hzDeq ▸ zD.property, ⟨z, hFH hzF, rfl⟩⟩
  have hπz_ne : (⟨π z, hπz_Cbar⟩ : Cbar) ≠ 1 := fun h1 ↦ by
    have h2 : π z = 1 := congrArg Subtype.val h1
    exact hzNF (hN_sub ▸ (QuotientGroup.eq_one_iff z).mp h2)
  obtain ⟨hCbar_fg, hCbar_nil⟩ := fg_and_isNilpotent_of_centralCyclicSeries S_Cbar
  obtain ⟨K_C, hKC_char, hKC_fi, hzKC, hKC_p⟩ :=
    gruenberg_exists_char_pgroup_quotient hCbar_no_p' hπz_ne
  -- Embed Cbar ≃* Cbar.subgroupOf Dbar ◁ Dbar and push K_C to Kbar ◁ Dbar!
  have hC_le_D : Cbar ≤ Dbar := hCbar_eq ▸ inf_le_left
  let eCD : Cbar ≃* Cbar.subgroupOf Dbar :=
    { toFun := fun a ↦ ⟨⟨a.val, hC_le_D a.property⟩, a.property⟩
      invFun := fun a ↦ ⟨a.val.val, a.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hC_in_D_norm : (Cbar.subgroupOf Dbar).Normal := by
    have hHbar_n : (H.map π).Normal := hH_n.map π (QuotientGroup.mk'_surjective N)
    refine ⟨fun a ha g' ↦ ?_⟩
    change (g' * a * g'⁻¹).val ∈ Cbar
    rw [hCbar_eq] at ha ⊢
    exact ⟨(g' * a * g'⁻¹).property, hHbar_n.conj_mem a.val ha.2 g'.val⟩
  let K_CD : Subgroup (Cbar.subgroupOf Dbar) := K_C.map eCD.toMonoidHom
  have hKCD_char : K_CD.Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun α ↦ ?_
    let β : Cbar ≃* Cbar := (eCD.trans α).trans eCD.symm
    have hfix := Subgroup.Characteristic.fixed hKC_char β
    ext x
    simp only [Subgroup.mem_comap, K_CD, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨y, hy, hyEq⟩
      have h1 : β (eCD.symm x) = y := by
        apply eCD.injective
        simp [β, hyEq]
      have hx_in : eCD.symm x ∈ K_C := by
        have hmem : eCD.symm x ∈ K_C.comap β.toMonoidHom := by
          change β (eCD.symm x) ∈ K_C; rw [h1]; exact hy
        rwa [hfix] at hmem
      exact ⟨eCD.symm x, hx_in, eCD.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      have h1 : β y ∈ K_C := by
        have hfix' := Subgroup.Characteristic.fixed hKC_char β⁻¹
        have hmem : β y ∈ K_C.comap (β⁻¹).toMonoidHom := by
          change β⁻¹ (β y) ∈ K_C; simpa using hy
        rwa [hfix'] at hmem
      exact ⟨β y, h1, by simp [β]⟩
  let Kbar : Subgroup Dbar := K_CD.map (Cbar.subgroupOf Dbar).subtype
  have hKbar_norm : Kbar.Normal := char_in_normal_is_normal' K_CD
  let E := Dbar ⧸ Kbar
  let qE : Dbar →* E := QuotientGroup.mk' Kbar
  let P : Subgroup E := (Cbar.subgroupOf Dbar).map qE
  have hP_norm : P.Normal := hC_in_D_norm.map qE (QuotientGroup.mk'_surjective Kbar)
  -- P ≃* Cbar ⧸ K_C is a finite p-group!
  let φP : Cbar →* P :=
    { toFun := fun a ↦
        ⟨qE ⟨a.val, hC_le_D a.property⟩, ⟨⟨a.val, hC_le_D a.property⟩, a.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one qE)
      map_mul' := fun a b ↦
        Subtype.ext (map_mul qE (⟨a.val, hC_le_D a.property⟩ : Dbar) ⟨b.val, hC_le_D b.property⟩) }
  have hφP_ker : φP.ker = K_C := by
    ext a
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change qE ⟨a.val, hC_le_D a.property⟩ = 1 ↔ a ∈ K_C
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    simp only [Kbar, K_CD, Subgroup.mem_map, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hba⟩
      have : b = a := Subtype.ext (congrArg (Subtype.val : Dbar → G ⧸ N) hba)
      exact this ▸ hb
    · intro ha
      exact ⟨eCD a, ⟨a, ha, rfl⟩, rfl⟩
  have hφP_surj : Function.Surjective φP := fun ⟨_, ⟨d, hd, rfl⟩⟩ ↦
    ⟨⟨d.val, hd⟩, Subtype.ext rfl⟩
  let eP : (Cbar ⧸ K_C) ≃* P :=
    (QuotientGroup.quotientMulEquivOfEq hφP_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φP hφP_surj)
  have hP_fin : Finite P := by
    have : Finite (Cbar ⧸ K_C) := Subgroup.finite_quotient_of_finiteIndex
    exact Finite.of_equiv _ eP.toEquiv
  have hP_p : IsPGroup p P := fun x ↦ by
    obtain ⟨q₀, rfl⟩ := eP.surjective x
    obtain ⟨t, ht⟩ := hKC_p q₀
    exact ⟨t, by rw [← map_pow, ht, map_one]⟩
  -- P.index = (Cbar.subgroupOf Dbar).index is coprime to p, hence Nat.Coprime (Nat.card P) P.index!
  let ψI : Dbar →* E ⧸ P := (QuotientGroup.mk' P).comp qE
  have hψI_ker : ψI.ker = Cbar.subgroupOf Dbar := by
    ext d
    simp only [MonoidHom.mem_ker, ψI, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, P, Subgroup.mem_map,
      Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨a, ha, had⟩
      have hdiff : a⁻¹ * d ∈ Kbar := QuotientGroup.eq.mp had
      have hdiffC : (a⁻¹ * d).val ∈ Cbar := by
        obtain ⟨b, _, hbEq⟩ := hdiff; exact hbEq ▸ b.property
      have hd_eq : d.val = a.val * (a⁻¹ * d).val := by simp
      rw [hd_eq]; exact Cbar.mul_mem ha hdiffC
    · intro hd; exact ⟨d, hd, rfl⟩
  let eI : (Dbar ⧸ Cbar.subgroupOf Dbar) ≃* (E ⧸ P) :=
    (QuotientGroup.quotientMulEquivOfEq hψI_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψI
        ((QuotientGroup.mk'_surjective P).comp (QuotientGroup.mk'_surjective Kbar)))
  have hP_idx : P.index = (Cbar.subgroupOf Dbar).index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_congr eI.symm.toEquiv]
  have hcop_P : Nat.Coprime (Nat.card P) P.index := by
    obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hP_p
    rw [he, hP_idx]
    exact hCbar_cop.pow_left e
  -- Apply Schur–Zassenhaus to P ◁ E to obtain a complement T of P!
  obtain ⟨T, hPT⟩ := Subgroup.exists_right_complement'_of_coprime hcop_P
  have hTP_sup : T ⊔ P = ⊤ := by
    rw [sup_comm]; exact hPT.sup_eq_top
  have hTP_inf : T ⊓ P = ⊥ := eq_bot_iff.mpr fun x ⟨hxT, hxP⟩ ↦ by
    have hinj := hPT.1 (a₁ := (⟨x, hxP⟩, 1)) (a₂ := (1, ⟨x, hxT⟩)) (by simp)
    have hp1 : (⟨x, hxP⟩ : P) = 1 := congrArg Prod.fst hinj
    exact Subgroup.mem_bot.mpr (congrArg (Subtype.val : P → E) hp1)
  -- Since H ≤ w*(G), Cbar ≤ Hbar ≤ w*(Gbar), so P ≤ w*(E)!
  have hP_marg : ∀ x ∈ P, IsMarginal E w x := by
    rintro _ ⟨a, haC, rfl⟩
    refine isMarginal_map qE (QuotientGroup.mk'_surjective Kbar) ?_
    intro gD j
    have haH : a.val ∈ H.map π := (hCbar_eq ▸ haC).2
    obtain ⟨h₀, hh₀, haEq⟩ := haH
    have hmarg_Gbar : IsMarginal (G ⧸ N) w a.val :=
      haEq ▸ isMarginal_map π (QuotientGroup.mk'_surjective N) (hH_marg h₀ hh₀)
    apply Dbar.subtype_injective
    rw [FreeGroup.map_evalWord, FreeGroup.map_evalWord]
    have hcomp : Dbar.subtype ∘ Function.update gD j (a * gD j) =
        Function.update (Dbar.subtype ∘ gD) j (a.val * (Dbar.subtype ∘ gD) j) := by
      funext r
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj]
    rw [hcomp]
    exact hmarg_Gbar (Dbar.subtype ∘ gD) j
  -- Hence verbalSubgroup E {w} ≤ T, so qE zD ∈ T ⊓ P = ⊥, forcing z ∈ K_C, contradiction!
  have hWE_le_T : Group.verbalSubgroup E {w} ≤ T :=
    (verbalSubgroup_le_of_sup_marginal hTP_sup hP_marg).trans (by
      rintro _ ⟨t, _, rfl⟩; exact t.property)
  have hqz_W : qE zD ∈ Group.verbalSubgroup E {w} := by
    rw [← Group.map_verbalSubgroup_of_surjective qE (QuotientGroup.mk'_surjective Kbar)]
    exact ⟨zD, hzDW, rfl⟩
  have hqz_P : qE zD ∈ P := ⟨zD, by change zD.val ∈ Cbar; rw [hzDeq]; exact hπz_Cbar, rfl⟩
  have hqz_bot : qE zD = 1 := by
    have hmem : qE zD ∈ T ⊓ P := ⟨hWE_le_T hqz_W, hqz_P⟩
    rwa [hTP_inf, Subgroup.mem_bot] at hmem
  have hzD_Kbar : zD ∈ Kbar := (QuotientGroup.eq_one_iff zD).mp hqz_bot
  obtain ⟨_, ⟨b, hbKC, rfl⟩, hbz⟩ := hzD_Kbar
  have hb_eq : b = ⟨π z, hπz_Cbar⟩ := Subtype.ext ((congrArg Subtype.val hbz).trans hzDeq)
  exact hzKC (hb_eq ▸ hbKC)

/-- **Segal–Stroud Verbal Ellipticity Theorem** (Stroud 1966; Segal 2009, Prop. 1.2.4 & Ch. 4):
Every word `w : FreeGroup (Fin n)` has finite verbal width in any virtually polycyclic group `G`.
Proved completely under standard Lean axioms (`{propext, Classical.choice, Quot.sound}`). -/
theorem exists_verbalWidth_of_isVirtuallyPolycyclic.{u}
    (G : Type u) [Group G] [Group.IsVirtuallyPolycyclic G]
    {n : ℕ} (w : FreeGroup (Fin n)) :
    ∃ N : ℕ, ∀ x ∈ Group.verbalSubgroup G {w},
      ∃ L : List ((Fin n → G) × Bool), L.length ≤ N ∧
        (L.map fun p ↦
          if p.2 then FreeGroup.evalWord w p.1 else (FreeGroup.evalWord w p.1)⁻¹).prod = x := by
  by_contra hnot
  have hnot' : ¬ HasFinWidth G w := hnot
  let P : Subgroup G → Prop := fun N ↦ ∃ _ : N.Normal, ¬ HasFinWidth (G ⧸ N) w
  have hbotP : P ⊥ := by
    refine ⟨inferInstance, fun hQ ↦ hnot' ?_⟩
    obtain ⟨N, hN⟩ := hQ
    refine ⟨N, fun x hx ↦ ?_⟩
    have h1 : QuotientGroup.quotientBot.symm x ∈
        Group.verbalSubgroup (G ⧸ (⊥ : Subgroup G)) {w} := by
      rw [← Group.map_verbalSubgroup_of_surjective QuotientGroup.quotientBot.symm.toMonoidHom
        QuotientGroup.quotientBot.symm.surjective]
      exact ⟨x, hx, rfl⟩
    have h2 := inWidth_map QuotientGroup.quotientBot.toMonoidHom (hN _ h1)
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using h2
  obtain ⟨M, ⟨hMn, hMnot⟩, hMmax⟩ :=
    exists_maximal_of_isVirtuallyPolycyclic P ⟨⊥, hbotP⟩
  have : Group.IsVirtuallyPolycyclic (G ⧸ M) :=
    isVirtuallyPolycyclic_of_surjective (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
  refine false_of_minimal_counterexample hMnot fun K _ hKne ↦ ?_
  by_contra hKnot
  let K' : Subgroup G := K.comap (QuotientGroup.mk' M)
  have hK'n : K'.Normal := ‹K.Normal›.comap (QuotientGroup.mk' M)
  have hMK' : M ≤ K' := fun m hm ↦ by
    change QuotientGroup.mk m ∈ K
    rw [(QuotientGroup.eq_one_iff m).mpr hm]
    exact K.one_mem
  let φ : G →* (G ⧸ M) ⧸ K := (QuotientGroup.mk' K).comp (QuotientGroup.mk' M)
  have hφ_ker : φ.ker = K' := by
    ext g
    simp only [MonoidHom.mem_ker, φ, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, K', Subgroup.mem_comap]
  let e : (G ⧸ K') ≃* ((G ⧸ M) ⧸ K) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ
        ((QuotientGroup.mk'_surjective K).comp (QuotientGroup.mk'_surjective M)))
  have hK'not : ¬ HasFinWidth (G ⧸ K') w := fun hfw ↦ hKnot (by
    obtain ⟨N, hN⟩ := hfw
    refine ⟨N, fun q hq ↦ ?_⟩
    have hq' : e.symm q ∈ Group.verbalSubgroup (G ⧸ K') {w} := by
      rw [← Group.map_verbalSubgroup_of_surjective e.symm.toMonoidHom e.symm.surjective]
      exact ⟨q, hq, rfl⟩
    simpa using inWidth_map e.toMonoidHom (hN _ hq'))
  have hK'eqM : K' = M := hMmax K' ⟨hK'n, hK'not⟩ hMK'
  apply hKne
  refine eq_bot_iff.mpr fun q hq ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg : g ∈ M := hK'eqM ▸ hq
  rw [Subgroup.mem_bot]
  exact (QuotientGroup.eq_one_iff g).mpr hg

end MainProof

end PaperLib
