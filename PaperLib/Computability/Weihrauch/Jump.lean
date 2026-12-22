/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Weihrauch.Admissibility
public import PaperLib.Computability.Weihrauch.Problem.Basic

/-!
# Limit Problems, Weihrauch Jumps, and Jump-Parallelization Commutation

This module establishes the core reducibility, non-realizability, monotonicity, and parallelization
commutation properties of sequential limit problems (`Weihrauch.Problem.limNat`,
`Weihrauch.Problem.lim`) and Weihrauch jumps (`Weihrauch.Problem.jump`,
`Weihrauch.Problem.iterJump`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). We prove the strong Weihrauch chain
`lpo ≤_{sW} limNat ≤_{sW} lim`, deduce that neither `limNatMulti` nor `limMulti` is continuously
realizable (yielding the strict separation `idBaire <_{sW} lim`), establish jump inflation
`P ≤_{sW} P.jump` (along with iterated jumps and global-continuity monotonicity
`Q.jump ≤_{sW} P.jump`), and show that the Weihrauch jump commutes up to strong Weihrauch
equivalence with countable parallelization: `P.infParallel.jump ≡_{sW} P.jump.infParallel`.

## Main results

* `Weihrauch.Problem.lpo_strongWeihrauchLe_limNat`, `Weihrauch.Problem.lpo_weihrauchLe_limNat`,
  `Weihrauch.Problem.strongWeihrauchLe_limNat_lim`, `Weihrauch.Problem.weihrauchLe_limNat_lim`,
  `Weihrauch.Problem.lpo_strongWeihrauchLe_lim`: strong and ordinary Weihrauch reductions among
  `lpo`, `limNat`, and `lim`.
* `Weihrauch.Problem.not_isContinuouslyRealizable_limNatMulti`,
  `Weihrauch.Problem.not_isContinuouslyRealizable_limMulti`,
  `Weihrauch.Problem.idBaire_strongWeihrauchLt_lim`: continuous non-realizability of discrete and
  Baire-space sequential limits and strict separation `idBaire <_{sW} lim`.
* `Weihrauch.Problem.strongWeihrauchLe_jump`, `Weihrauch.Problem.weihrauchLe_jump`,
  `Weihrauch.Problem.strongWeihrauchLe_iterJump_succ`,
  `Weihrauch.Problem.strongWeihrauchLe_iterJump_of_le`,
  `Weihrauch.Problem.strongWeihrauchLe_jump_of_continuous`: inflation and monotonicity laws for
  Weihrauch jumps and iterated jumps.
* `Weihrauch.Problem.strongWeihrauchEquiv_jump_infParallel`,
  `Weihrauch.Problem.weihrauchEquiv_jump_infParallel`: strong and ordinary Weihrauch commutation of
  `Problem.jump` with `Problem.infParallel`.

## References

* K. Weihrauch, *Computable Analysis: An Introduction*, Springer, Berlin, 2000,
  ISBN `3-540-66817-9`, Zbl `0956.68056`.
* V. Brattka, *Effective Borel measurability and reducibility of functions*,
  Mathematical Logic Quarterly 51 (2005), 19–44, `doi:10.1002/malq.200310125`.
* V. Brattka, G. Gherardi, and A. Marcone, *The Bolzano–Weierstrass Theorem is the jump of
  Weak Kőnig's Lemma*, Annals of Pure and Applied Logic 163 (2012), 623–655,
  `doi:10.1016/j.apal.2011.10.006`.
* V. Brattka and A. Pauly, *On the algebraic structure of Weihrauch degrees*,
  Logical Methods in Computer Science 14 (2018), `doi:10.23638/lmcs-14(4:4)2018`.
* V. Brattka, G. Gherardi, and A. Pauly, *Weihrauch Complexity in Computable Analysis*,
  in *Handbook of Computability and Complexity in Analysis*, Springer, Cham, 2021,
  `doi:10.1007/978-3-030-59234-9_11`.
* Uri Andrews, Steffen Lempp, Alberto Marcone, Joseph S. Miller, Manlio Valenti, *A jump
  operator on the Weihrauch degrees*, arXiv:2402.13163 (2024) (source licensed under CC BY 4.0).

## Tags

computable analysis, Weihrauch reducibility, Weihrauch jump, limit problem, parallelization
-/

public section

namespace Weihrauch.Problem

section LimitProblems

private lemma toMultifunction_realizerDom_eq {X Y : Type*} (P : Problem X Y) :
    P.toMultifunction.realizerDom P.ρX = P.realizerDom := by
  ext u
  simp [Multifunction.mem_realizerDom_iff, mem_realizerDom_iff]

private lemma realizable_of_strongWeihrauchLe_aux {X Y Z W : Type*} {Q : Problem X Y}
    {P : Problem Z W} (hQP : Q.StrongWeihrauchLe P)
    (hP : P.toMultifunction.IsContinuouslyRealizable P.ρX P.ρY) :
    Q.toMultifunction.IsContinuouslyRealizable Q.ρX Q.ρY := by
  rcases (strongWeihrauchLe_iff Q P).mp hQP with ⟨K, H, hK_c, hK_d, hH_c, h_spec⟩
  rcases (P.toMultifunction.isContinuouslyRealizable_iff P.ρX P.ρY).mp hP with ⟨G, hG⟩
  rcases (P.toMultifunction.isContinuousRealizer_iff P.ρX P.ρY G).mp hG with ⟨hG_c, hG_r⟩
  have hG_real := (P.toMultifunction.isRealizer_iff P.ρX P.ρY G).mp hG_r
  refine (Q.toMultifunction.isContinuouslyRealizable_iff Q.ρX Q.ρY).mpr
    ⟨H ∘ G ∘ K, (Q.toMultifunction.isContinuousRealizer_iff Q.ρX Q.ρY _).mpr ⟨?_, ?_⟩⟩
  · rw [toMultifunction_realizerDom_eq Q]
    have hGK_c : ContinuousOn (G ∘ K) Q.realizerDom := by
      rw [toMultifunction_realizerDom_eq P] at hG_c
      exact hG_c.comp hK_c hK_d
    refine hH_c.comp hGK_c fun u hu ↦ ?_
    rcases (P.mem_realizerDom_iff).mp (hK_d u hu) with ⟨z, hz_name, hz_dom⟩
    rw [P.dom_eq] at hz_dom
    rcases hG_real (K u) z hz_name hz_dom with ⟨w, hw_mem, hw_name⟩
    exact (Q.mem_strongPostDom_iff P K).mpr ⟨u, hu, z, w, hz_name, hw_name, hw_mem⟩
  · refine (Q.toMultifunction.isRealizer_iff Q.ρX Q.ρY _).mpr fun u x hu hx ↦ ?_
    have hu_dom : u ∈ Q.realizerDom :=
      (Q.mem_realizerDom_iff).mpr ⟨x, hu, (Q.dom_eq).symm ▸ hx⟩
    rcases (P.mem_realizerDom_iff).mp (hK_d u hu_dom) with ⟨z, hz_name, hz_dom⟩
    rcases hG_real (K u) z hz_name ((P.dom_eq).symm ▸ hz_dom) with ⟨w, hw_mem, hw_name⟩
    exact h_spec u x z (G (K u)) w hu ((Q.dom_eq).symm ▸ hx) hz_name hw_name hw_mem

private def lpoPrefixZero (u : ℕ → ℕ) : ℕ → Bool
  | 0 => decide (u 0 = 0)
  | n + 1 => lpoPrefixZero u n && decide (u (n + 1) = 0)

private lemma lpoPrefixZero_eq_true_iff (u : ℕ → ℕ) (n : ℕ) :
    lpoPrefixZero u n = true ↔ ∀ k ≤ n, u k = 0 := by
  induction n with
  | zero =>
    simp only [lpoPrefixZero, Nat.le_zero, forall_eq, decide_eq_true_eq]
  | succ n ih =>
    simp only [lpoPrefixZero, Bool.and_eq_true, ih, decide_eq_true_eq]
    exact ⟨fun ⟨h₁, h₂⟩ k hk ↦ by
        rcases Nat.of_le_succ hk with hle | rfl
        · exact h₁ k hle
        · exact h₂,
      fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (n + 1) le_rfl⟩⟩

private lemma continuous_lpoPrefixZero (n : ℕ) :
    Continuous (fun u : ℕ → ℕ ↦ lpoPrefixZero u n) := by
  induction n with
  | zero =>
    exact (continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (m = 0))).comp
      (continuous_apply 0)
  | succ n ih =>
    have h_step : Continuous (fun u : ℕ → ℕ ↦ decide (u (n + 1) = 0)) :=
      (continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (m = 0))).comp
        (continuous_apply (n + 1))
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
      (ih.prodMk h_step)

private def lpoToLimNatPre (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  if lpoPrefixZero u n then 0 else 1

private lemma continuous_lpoToLimNatPre : Continuous lpoToLimNatPre :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (0 : ℕ) else 1)).comp
      (continuous_lpoPrefixZero n)

private lemma tendsto_lpoToLimNatPre (u : ℕ → ℕ) :
    Filter.Tendsto (lpoToLimNatPre u) Filter.atTop (nhds (if lpoFun u then 0 else 1)) := by
  cases hb : lpoFun u
  · rcases (lpoFun_eq_false_iff u).mp hb with ⟨k₀, hk₀⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k₀] with n hn
    have hfalse : lpoPrefixZero u n = false :=
      Bool.eq_false_iff.mpr fun hp ↦ hk₀ ((lpoPrefixZero_eq_true_iff u n).mp hp k₀ hn)
    simp [lpoToLimNatPre, hfalse]
  · have hu : u = fun _ ↦ 0 := (lpoFun_eq_true_iff u).mp hb
    have hall : lpoToLimNatPre u = fun _ ↦ 0 := by
      ext n
      have hp : lpoPrefixZero u n = true :=
        (lpoPrefixZero_eq_true_iff u n).mpr fun k _ ↦ congrFun hu k
      simp [lpoToLimNatPre, hp]
    rw [hall]
    exact tendsto_const_nhds

/-- The Limited Principle of Omniscience `lpo` strongly Weihrauch reduces to the discrete limit
problem `limNat`. -/
theorem lpo_strongWeihrauchLe_limNat : lpo.StrongWeihrauchLe limNat := by
  refine (strongWeihrauchLe_iff lpo limNat).mpr
    ⟨lpoToLimNatPre, _root_.id, continuous_lpoToLimNatPre.continuousOn, ?_, continuousOn_id, ?_⟩
  · intro u _
    rw [limNat_realizerDom]
    exact ⟨if lpoFun u then 0 else 1, tendsto_lpoToLimNatPre u⟩
  · intro u x z v w hu _ hz hv hw
    simp only [lpo_ρX, Representation.isName_idBaire_iff] at hu
    simp only [limNat_ρX, Representation.isName_idBaire_iff] at hz
    simp only [limNat_ρY, Representation.isName_natRep_iff] at hv
    simp only [limNat_toMultifunction, mem_limNatMulti_iff] at hw
    have hw_eq : w = if lpoFun x then 0 else 1 :=
      tendsto_nhds_unique hw (hu ▸ hz ▸ tendsto_lpoToLimNatPre u)
    refine ⟨lpoFun x, by simp, ?_⟩
    simp only [lpo_ρY, Representation.isName_boolRep_iff, _root_.id_eq, hv, hw_eq]
    cases lpoFun x <;> simp

/-- The Limited Principle of Omniscience `lpo` Weihrauch reduces to the discrete limit problem
`limNat`. -/
theorem lpo_weihrauchLe_limNat : lpo.WeihrauchLe limNat :=
  lpo_strongWeihrauchLe_limNat.weihrauchLe

/-- The discrete limit problem `limNat` strongly Weihrauch reduces to the Baire-space sequential
limit problem `lim`. -/
theorem strongWeihrauchLe_limNat_lim : limNat.StrongWeihrauchLe lim := by
  let K : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ pairSeq (fun n _ ↦ u n)
  have hK : Continuous K :=
    continuous_pairSeq.comp (continuous_pi fun n ↦ continuous_pi fun _ ↦ continuous_apply n)
  refine (strongWeihrauchLe_iff limNat lim).mpr
    ⟨K, _root_.id, hK.continuousOn, ?_, continuousOn_id, ?_⟩
  · intro u hu
    rw [limNat_realizerDom] at hu
    rcases hu with ⟨k, hk⟩
    rw [lim_realizerDom]
    refine ⟨fun _ ↦ k, ?_⟩
    simpa [K] using (tendsto_pi_nhds.mpr fun _ ↦ hk :
      Filter.Tendsto (fun n _ : ℕ ↦ u n) Filter.atTop (nhds (fun _ : ℕ ↦ k)))
  · intro u x z v w hu hx hz hv hw
    simp only [limNat_ρX, Representation.isName_idBaire_iff] at hu
    simp only [lim_ρX, lim_ρY, Representation.isName_idBaire_iff] at hz hv
    simp only [lim_toMultifunction, mem_limMulti_iff] at hw
    rw [limNat_dom] at hx
    rcases hx with ⟨k, hk⟩
    have hz_lim : Filter.Tendsto (unpairSeq z) Filter.atTop (nhds (fun _ ↦ k)) := by
      rw [← hz, hu]
      simpa [K] using (tendsto_pi_nhds.mpr fun _ ↦ hk :
        Filter.Tendsto (fun n _ : ℕ ↦ x n) Filter.atTop (nhds (fun _ : ℕ ↦ k)))
    have hw_eq : w = fun _ ↦ k := tendsto_nhds_unique hw hz_lim
    refine ⟨k, by simpa using hk, ?_⟩
    simp [hv, hw_eq]

/-- The discrete limit problem `limNat` Weihrauch reduces to the Baire-space sequential limit
problem `lim`. -/
theorem weihrauchLe_limNat_lim : limNat.WeihrauchLe lim :=
  strongWeihrauchLe_limNat_lim.weihrauchLe

/-- The Limited Principle of Omniscience `lpo` strongly Weihrauch reduces to the Baire-space
sequential limit problem `lim`. -/
theorem lpo_strongWeihrauchLe_lim : lpo.StrongWeihrauchLe lim :=
  lpo_strongWeihrauchLe_limNat.trans strongWeihrauchLe_limNat_lim

/-- The discrete sequential limit multi-function `limNatMulti` is not continuously
`(idBaire, natRep)`-realizable. -/
theorem not_isContinuouslyRealizable_limNatMulti :
    ¬ limNatMulti.IsContinuouslyRealizable Representation.idBaire Representation.natRep :=
  fun h ↦ Representation.not_isContinuouslyRealizable_lpoFun
    (realizable_of_strongWeihrauchLe_aux lpo_strongWeihrauchLe_limNat h)

/-- The Baire-space sequential limit multi-function `limMulti` is not continuously
`(idBaire, idBaire)`-realizable. -/
theorem not_isContinuouslyRealizable_limMulti :
    ¬ limMulti.IsContinuouslyRealizable Representation.idBaire Representation.idBaire :=
  fun h ↦ not_isContinuouslyRealizable_limNatMulti
    (realizable_of_strongWeihrauchLe_aux strongWeihrauchLe_limNat_lim h)

/-- The Baire-space identity problem `idBaire` strictly strongly Weihrauch reduces to `lim`. -/
theorem idBaire_strongWeihrauchLt_lim : idBaire.StrongWeihrauchLt lim := by
  refine (strongWeihrauchLt_iff idBaire lim).mpr ⟨?_, ?_⟩
  · let K : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ pairSeq (fun _ ↦ u)
    have hK : Continuous K := continuous_pairSeq.comp (continuous_pi fun _ ↦ continuous_id)
    refine (strongWeihrauchLe_iff idBaire lim).mpr
      ⟨K, _root_.id, hK.continuousOn, ?_, continuousOn_id, ?_⟩
    · intro u _
      rw [lim_realizerDom]
      exact ⟨u, by simp [K]⟩
    · intro u x z v w hu _ hz hv hw
      simp only [idBaire_ρX, Representation.isName_idBaire_iff] at hu
      simp only [lim_ρX, lim_ρY, Representation.isName_idBaire_iff] at hz hv
      simp only [lim_toMultifunction, mem_limMulti_iff] at hw
      have hz_lim : Filter.Tendsto (unpairSeq z) Filter.atTop (nhds x) := by
        rw [← hz, hu]
        simp [K]
      have hw_eq : w = x := tendsto_nhds_unique hw hz_lim
      exact ⟨x, by simp, by simp [hv, hw_eq]⟩
  · exact fun h ↦ not_isContinuouslyRealizable_limMulti
      (realizable_of_strongWeihrauchLe_aux h
        (Multifunction.isContinuouslyRealizable_id Representation.idBaire))

end LimitProblems

section Jumps

private lemma strongWeihrauchLe_of_translates_ρX {X Y : Type*} {Q P : Problem X Y}
    (hX : Q.ρX.Translates P.ρX) (hY : Q.ρY = P.ρY)
    (hf : Q.toMultifunction = P.toMultifunction) : Q.StrongWeihrauchLe P := by
  rcases (Representation.translates_iff_exists Q.ρX P.ρX).mp hX with ⟨F, hF_cont, hF_name⟩
  refine (strongWeihrauchLe_iff Q P).mpr
    ⟨F, _root_.id, hF_cont.mono fun _ hu ↦ mem_ρX_dom_of_mem_realizerDom hu, ?_,
      continuousOn_id, ?_⟩
  · intro u hu
    rcases (Q.mem_realizerDom_iff).mp hu with ⟨x, hux, hx⟩
    rw [Q.dom_eq, hf, ← P.dom_eq] at hx
    exact (P.mem_realizerDom_iff).mpr ⟨x, hF_name u x hux, hx⟩
  · intro u x z v w hu _ hz hv hw
    have hxz : x = z := (hF_name u x hu).unique hz
    rw [← hf, ← hxz] at hw
    rw [← hY] at hv
    exact ⟨w, hw, hv⟩

/-- Every bundled problem `P` strongly Weihrauch reduces to its Weihrauch jump `P.jump`. -/
theorem strongWeihrauchLe_jump {X Y : Type*} (P : Problem X Y) : P.StrongWeihrauchLe P.jump :=
  strongWeihrauchLe_of_translates_ρX (Representation.translates_jump P.ρX)
    (jump_ρY P).symm (jump_toMultifunction P).symm

/-- Every bundled problem `P` Weihrauch reduces to its Weihrauch jump `P.jump`. -/
theorem weihrauchLe_jump {X Y : Type*} (P : Problem X Y) : P.WeihrauchLe P.jump :=
  (strongWeihrauchLe_jump P).weihrauchLe

/-- For every `n : ℕ`, the `n`-th iterated jump `P.iterJump n` strongly Weihrauch reduces to
`P.iterJump (n + 1)`. -/
theorem strongWeihrauchLe_iterJump_succ {X Y : Type*} (n : ℕ) (P : Problem X Y) :
    (P.iterJump n).StrongWeihrauchLe (P.iterJump (n + 1)) := by
  rw [iterJump_succ]
  exact strongWeihrauchLe_jump (P.iterJump n)

/-- Iterated Weihrauch jumps are monotone in the iteration count under `StrongWeihrauchLe`. -/
theorem strongWeihrauchLe_iterJump_of_le {X Y : Type*} {m n : ℕ} (hmn : m ≤ n)
    (P : Problem X Y) : (P.iterJump m).StrongWeihrauchLe (P.iterJump n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact StrongWeihrauchLe.refl (P.iterJump m)
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (Nat.le_add_right m d)).trans (strongWeihrauchLe_iterJump_succ (m + d) P)

/-- If `(K, H)` witnesses `Q ≤_{sW} P` with `K : (ℕ → ℕ) → (ℕ → ℕ)` globally continuous on Baire
space, then `Q.jump ≤_{sW} P.jump`. -/
theorem strongWeihrauchLe_jump_of_continuous {X Y Z W : Type*} {Q : Problem X Y}
    {P : Problem Z W} {K H : (ℕ → ℕ) → (ℕ → ℕ)} (hK_cont : Continuous K)
    (hK_dom : ∀ u ∈ Q.realizerDom, K u ∈ P.realizerDom)
    (hH_cont : ContinuousOn H (Q.strongPostDom P K))
    (hH_spec : ∀ u x z v w, Q.ρX.IsName u x → x ∈ Q.dom → P.ρX.IsName (K u) z →
      P.ρY.IsName v w → w ∈ P.toMultifunction z →
      ∃ y ∈ Q.toMultifunction x, Q.ρY.IsName (H v) y) :
    Q.jump.StrongWeihrauchLe P.jump := by
  let K' : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦ pairSeq (fun n ↦ K (unpairSeq p n))
  have hK'_cont : Continuous K' :=
    continuous_pairSeq.comp (continuous_pi fun n ↦
      hK_cont.comp ((continuous_apply n).comp continuous_unpairSeq))
  have hK'_lim : ∀ {p q : ℕ → ℕ}, Filter.Tendsto (unpairSeq p) Filter.atTop (nhds q) →
      Filter.Tendsto (unpairSeq (K' p)) Filter.atTop (nhds (K q)) := by
    intro p q hpq
    simpa [K', Function.comp_def] using (hK_cont.tendsto q).comp hpq
  refine (strongWeihrauchLe_iff Q.jump P.jump).mpr
    ⟨K', H, hK'_cont.continuousOn, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_jump_realizerDom_iff.mp hp with ⟨q, hq_dom, hq_lim⟩
    exact mem_jump_realizerDom_iff.mpr ⟨K q, hK_dom q hq_dom, hK'_lim hq_lim⟩
  · refine hH_cont.mono fun v hv ↦ ?_
    rcases (Q.jump.mem_strongPostDom_iff P.jump K').mp hv with ⟨p, hp, z, w, hz, hv_w, hw_z⟩
    rcases mem_jump_realizerDom_iff.mp hp with ⟨q, hq_dom, hq_lim⟩
    simp only [jump_ρX, Representation.isName_jump_iff] at hz
    rcases hz with ⟨r, hr_lim, hr_name⟩
    have hr_eq : r = K q := tendsto_nhds_unique hr_lim (hK'_lim hq_lim)
    simp only [jump_ρY] at hv_w
    simp only [jump_toMultifunction] at hw_z
    exact (Q.mem_strongPostDom_iff P K).mpr ⟨q, hq_dom, z, w, hr_eq ▸ hr_name, hv_w, hw_z⟩
  · intro p x z v w hp hx hz hv hw
    simp only [jump_ρX, Representation.isName_jump_iff] at hp hz
    rcases hp with ⟨q, hq_lim, hq_name⟩
    rcases hz with ⟨r, hr_lim, hr_name⟩
    have hr_eq : r = K q := tendsto_nhds_unique hr_lim (hK'_lim hq_lim)
    rw [jump_dom] at hx
    simp only [jump_ρY] at hv
    simp only [jump_toMultifunction] at hw
    exact hH_spec q x z v w hq_name hx (hr_eq ▸ hr_name) hv hw

end Jumps

section Commutation

/-- The Weihrauch jump of a countable parallelization `P.infParallel.jump` is strongly Weihrauch
equivalent to the countable parallelization of the jump `P.jump.infParallel`. -/
theorem strongWeihrauchEquiv_jump_infParallel {X Y : Type*} (P : Problem X Y) :
    P.infParallel.jump.StrongWeihrauchEquiv P.jump.infParallel := by
  rcases (Representation.equiv_iff _ _).mp (Representation.equiv_jump_seqRep P.ρX) with ⟨h₁, h₂⟩
  exact (strongWeihrauchEquiv_iff _ _).mpr
    ⟨strongWeihrauchLe_of_translates_ρX h₁ (by simp) (by simp),
      strongWeihrauchLe_of_translates_ρX h₂ (by simp) (by simp)⟩

/-- The Weihrauch jump of a countable parallelization `P.infParallel.jump` is Weihrauch equivalent
to the countable parallelization of the jump `P.jump.infParallel`. -/
theorem weihrauchEquiv_jump_infParallel {X Y : Type*} (P : Problem X Y) :
    P.infParallel.jump.WeihrauchEquiv P.jump.infParallel :=
  (strongWeihrauchEquiv_jump_infParallel P).weihrauchEquiv

end Commutation

end Weihrauch.Problem
