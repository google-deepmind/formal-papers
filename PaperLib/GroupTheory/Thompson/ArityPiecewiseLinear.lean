module

public import PaperLib.GroupTheory.Thompson.ArityCantorCoding

/-!
# Piecewise-Linear Realizations of $F_n$ and $T_n$ on $[0, 1]$ and $S^1$

This module defines $n$-adic piecewise-linear homeomorphisms of `unitInterval` ($[0, 1]$) and
`UnitAddCircle` ($S^1 = \mathbb{R} / \mathbb{Z}$) for every integer branching arity $n \ge 2$,
proves that endpoint compatibility on $S^1$ forces piecewise-linear interval permutations to be
cyclic shifts, constructs canonical group homomorphisms `intervalHomeomorph` and
`circleHomeomorph` from `ThompsonGroupVn.thompsonFn (Fin n)` and
`ThompsonGroupVn.thompsonTn (Fin n)`, and establishes group isomorphisms onto
`ThompsonGroupVn.thompsonFnIntervalSubgroup` and `ThompsonGroupVn.thompsonTnCircleSubgroup`.

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology
open PaperLib (ArityTree)
open PaperLib.ArityTree
open scoped Finset

namespace ThompsonGroupVn

/-! ### 1. Piecewise-linear predicates and cyclic-shift rigidity on $S^1$ -/

section PLPredicates

/-- An orientation-preserving piecewise-linear self-homeomorphism of `unitInterval` taking an
$n$-adic subdivision `a` onto an $n$-adic subdivision `b` affinely on each subinterval. -/
def IsNAdicPLInterval (n : ℕ) (f : unitInterval ≃ₜ unitInterval) : Prop :=
  ∃ (M : ℕ) (a b : Fin (M + 1) → ℝ),
    IsNAdicSubdiv n M a ∧ IsNAdicSubdiv n M b ∧
    ∀ (i : Fin M) (t : unitInterval), (t : ℝ) ∈ Set.Icc (a i.castSucc) (a i.succ) →
      (f t : ℝ) = b i.castSucc +
        ((b i.succ - b i.castSucc) / (a i.succ - a i.castSucc)) * ((t : ℝ) - a i.castSucc)

theorem isNAdicPLInterval_def (n : ℕ) (f : unitInterval ≃ₜ unitInterval) :
    IsNAdicPLInterval n f =
      ∃ (M : ℕ) (a b : Fin (M + 1) → ℝ),
        IsNAdicSubdiv n M a ∧ IsNAdicSubdiv n M b ∧
        ∀ (i : Fin M) (t : unitInterval), (t : ℝ) ∈ Set.Icc (a i.castSucc) (a i.succ) →
          (f t : ℝ) = b i.castSucc +
            ((b i.succ - b i.castSucc) / (a i.succ - a i.castSucc)) *
              ((t : ℝ) - a i.castSucc) := by rfl

/-- An orientation-preserving piecewise-linear self-homeomorphism of `UnitAddCircle` taking an
$n$-adic subdivision `a` onto an $n$-adic subdivision `b` affinely on each subinterval via a leaf
bijection `σ`. -/
def IsNAdicPLCircle (n : ℕ) (f : UnitAddCircle ≃ₜ UnitAddCircle) : Prop :=
  ∃ (M : ℕ) (a b : Fin (M + 1) → ℝ) (σ : Equiv.Perm (Fin M)),
    IsNAdicSubdiv n M a ∧ IsNAdicSubdiv n M b ∧
    ∀ (i : Fin M) (t : ℝ), t ∈ Set.Icc (a i.castSucc) (a i.succ) →
      f (t : UnitAddCircle) =
        ((b (σ i).castSucc +
          ((b (σ i).succ - b (σ i).castSucc) / (a i.succ - a i.castSucc)) *
            (t - a i.castSucc) : ℝ) : UnitAddCircle)

theorem isNAdicPLCircle_def (n : ℕ) (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    IsNAdicPLCircle n f =
      ∃ (M : ℕ) (a b : Fin (M + 1) → ℝ) (σ : Equiv.Perm (Fin M)),
        IsNAdicSubdiv n M a ∧ IsNAdicSubdiv n M b ∧
        ∀ (i : Fin M) (t : ℝ), t ∈ Set.Icc (a i.castSucc) (a i.succ) →
          f (t : UnitAddCircle) =
            ((b (σ i).castSucc +
              ((b (σ i).succ - b (σ i).castSucc) / (a i.succ - a i.castSucc)) *
                (t - a i.castSucc) : ℝ) : UnitAddCircle) := by rfl

/-- Endpoint compatibility on `UnitAddCircle` automatically forces any interval bijection `σ`
realizing `IsNAdicPLCircle` to be a cyclic shift (`ThompsonGroupV.IsCyclicEquiv σ`). -/
theorem isCyclicEquiv_of_isNAdicPLCircle {n : ℕ} {f : UnitAddCircle ≃ₜ UnitAddCircle}
    {M : ℕ} {a b : Fin (M + 1) → ℝ} {σ : Equiv.Perm (Fin M)}
    (ha : IsNAdicSubdiv n M a) (hb : IsNAdicSubdiv n M b)
    (hf : ∀ (i : Fin M) (t : ℝ), t ∈ Set.Icc (a i.castSucc) (a i.succ) →
      f (t : UnitAddCircle) =
        ((b (σ i).castSucc +
          ((b (σ i).succ - b (σ i).castSucc) / (a i.succ - a i.castSucc)) *
            (t - a i.castSucc) : ℝ) : UnitAddCircle)) :
    ThompsonGroupV.IsCyclicEquiv (σ : Fin M ≃ Fin M) := by
  rw [isNAdicSubdiv_def] at ha hb
  rcases ha with ⟨hMpos, ha0, haM, hastrict, _⟩
  rcases hb with ⟨_, hb0, hbM, hbstrict, _⟩
  rw [← ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff hMpos]
  have hadj : ∀ i : Fin M,
      ((σ ⟨(i.val + 1) % M, Nat.mod_lt _ hMpos⟩ : Fin M) : ℕ) = ((σ i : ℕ) + 1) % M := by
    intro i
    let i' : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hMpos⟩
    have ha_ne : a i.succ - a i.castSucc ≠ 0 := sub_ne_zero.mpr (hastrict i.castSucc_lt_succ).ne'
    have hpt1 : f (a i.succ : UnitAddCircle) = (b (σ i).succ : UnitAddCircle) := by
      have hmem : a i.succ ∈ Set.Icc (a i.castSucc) (a i.succ) :=
        ⟨(hastrict i.castSucc_lt_succ).le, le_rfl⟩
      rw [hf i (a i.succ) hmem, div_mul_cancel₀ _ ha_ne]; simp
    have hpt2 : f (a i'.castSucc : UnitAddCircle) = (b (σ i').castSucc : UnitAddCircle) := by
      have hmem : a i'.castSucc ∈ Set.Icc (a i'.castSucc) (a i'.succ) :=
        ⟨le_rfl, (hastrict i'.castSucc_lt_succ).le⟩
      rw [hf i' (a i'.castSucc) hmem]; simp
    have ha_eq : (a i.succ : UnitAddCircle) = (a i'.castSucc : UnitAddCircle) := by
      by_cases hi : i.val + 1 < M
      · have hi' : i'.castSucc = i.succ := Fin.ext (by simp [i', Nat.mod_eq_of_lt hi])
        rw [hi']
      · have hi1 : i.val + 1 = M := by have := i.isLt; omega
        have his : i.succ = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simpa using hi1)
        have hi'0 : i'.castSucc = 0 := Fin.ext (by simp [i', hi1])
        rw [his, haM, hi'0, ha0]
        simp
    have hbeq : (b (σ i).succ : UnitAddCircle) = (b (σ i').castSucc : UnitAddCircle) := by
      rw [← hpt1, ← hpt2, ha_eq]
    have hbq_mem : b (σ i').castSucc ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      refine ⟨?_, ?_⟩
      · simpa [hb0] using hbstrict.monotone (Fin.zero_le (σ i').castSucc)
      · have hlt : (σ i').castSucc < ⟨M, Nat.lt_succ_self M⟩ := by simp [Fin.lt_def]
        simpa [hbM] using hbstrict hlt
    by_cases hsi : (σ i : ℕ) + 1 < M
    · have hbp_mem : b (σ i).succ ∈ Set.Ico (0 : ℝ) (0 + 1) := by
        rw [zero_add]
        refine ⟨?_, ?_⟩
        · simpa [hb0] using hbstrict.monotone (Fin.zero_le (σ i).succ)
        · have hlt : (σ i).succ < ⟨M, Nat.lt_succ_self M⟩ := by
            simp only [Fin.lt_def, Fin.val_succ]; omega
          simpa [hbM] using hbstrict hlt
      have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico hbp_mem hbq_mem).mp hbeq
      have hfin := hbstrict.injective hreal
      have hval := congrArg Fin.val hfin
      simpa [i', Nat.mod_eq_of_lt hsi] using hval.symm
    · have hsilast : (σ i : ℕ) = M - 1 := by have := (σ i).isLt; omega
      have hps : (σ i).succ = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp [hsilast]; omega)
      rw [hps, hbM] at hbeq
      have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
      have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
      have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0mem hbq_mem).mp (h10.symm.trans hbeq)
      have hfin := hbstrict.injective (hb0.symm ▸ hreal.symm)
      have hval := congrArg Fin.val hfin
      have hsi1 : (σ i : ℕ) + 1 = M := by have := (σ i).isLt; omega
      have hmod : ((σ i : ℕ) + 1) % M = 0 := by rw [hsi1, Nat.mod_self]
      simpa [i', hmod] using hval
  exact (ThompsonGroupV.cyclicBreakCountEquiv_eq_zero_iff hMpos σ).mpr
    (ThompsonGroupV.isCyclicEquiv_iff.mpr ⟨(σ ⟨0, hMpos⟩ : ℕ), fun i ↦ by
      have hind : ∀ k : ℕ, (hk : k < M) → ((σ ⟨k, hk⟩ : Fin M) : ℕ) =
          (k + (σ ⟨0, hMpos⟩ : ℕ)) % M := fun k ↦ by
        induction k with
        | zero => intro hk; simp [Nat.mod_eq_of_lt (σ ⟨0, hMpos⟩).isLt]
        | succ k ih =>
          intro hk
          have hk0 : k < M := by omega
          have hstep := hadj ⟨k, hk0⟩
          have hmod_step : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk
          have h1 : ((σ ⟨k + 1, hk⟩ : Fin M) : ℕ) = ((σ ⟨k, hk0⟩ : ℕ) + 1) % M := by
            simpa [hmod_step] using hstep
          rw [h1, ih hk0, Nat.mod_add_mod]
          congr 1; omega
      exact hind i.val i.isLt⟩)

end PLPredicates

/-! ### 2. Quotient compatibility and canonical embeddings on $[0, 1]$ and $S^1$ -/

section Realizations

private lemma cantorToUnitReal_smul_eq_of_mem_thompsonFn {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {g : ThompsonGroupVn (Fin n)} (hg : g ∈ thompsonFn (Fin n)) {x y : ℕ → Fin n}
    (hxy : cantorToUnitReal n x = cantorToUnitReal n y) :
    cantorToUnitReal n (g • x) = cantorToUnitReal n (g • y) := by
  rw [mem_thompsonFn_iff] at hg
  obtain ⟨D, R, σ, hσ, rfl⟩ := hg
  let i := D.leafIdx x
  let j := D.leafIdx y
  wlog hij : i ≤ j generalizing x y with H
  · exact (H hxy.symm (le_of_not_ge hij)).symm
  have hxw : x = PiNat.prependWord (D.leafAddr i) (D.leafTail x) :=
    (D.prependWord_leafAddr_leafTail x).symm
  have hyw : y = PiNat.prependWord (D.leafAddr j) (D.leafTail y) :=
    (D.prependWord_leafAddr_leafTail y).symm
  have hgx : mkTreePair D R σ • x = PiNat.prependWord (R.leafAddr (σ i)) (D.leafTail x) := by
    conv_lhs => rw [hxw, mkTreePair_smul_prependWord]
  have hgy : mkTreePair D R σ • y = PiNat.prependWord (R.leafAddr (σ j)) (D.leafTail y) := by
    conv_lhs => rw [hyw, mkTreePair_smul_prependWord]
  rcases eq_or_lt_of_le hij with heq | hlt
  · have htx_eq : cantorToUnitReal n (D.leafTail x) = cantorToUnitReal n (D.leafTail y) := by
      have h1 := hxy
      rw [hxw, hyw, heq, cantorToUnitReal_prependWord hn, cantorToUnitReal_prependWord hn] at h1
      have hpos : ((n : ℝ) ^ (D.leafAddr j).length)⁻¹ ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (by linarith)
    rw [hgx, hgy, heq, cantorToUnitReal_prependWord hn, cantorToUnitReal_prependWord hn, htx_eq]
  · have hD_strict := strictMono_treeEndpoints hn D
    have hup_lo : adicUpper n (D.leafAddr i) ≤ adicLower n (D.leafAddr j) := by
      rw [← treeEndpoints_succ hn D i, ← treeEndpoints_castSucc D j]
      exact hD_strict.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hlt)
    have hxm :=
      cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn (D.mem_wordCylinder_leafAddr_leafIdx x)
    have hym :=
      cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn (D.mem_wordCylinder_leafAddr_leafIdx y)
    have hx_up : cantorToUnitReal n x = adicUpper n (D.leafAddr i) := by
      change cantorToUnitReal n x = adicUpper n (D.leafAddr (D.leafIdx x))
      linarith [hxm.2, hym.1, hxy, hup_lo]
    have hy_lo : cantorToUnitReal n y = adicLower n (D.leafAddr j) := by
      change cantorToUnitReal n y = adicLower n (D.leafAddr (D.leafIdx y))
      linarith [hxm.2, hym.1, hxy, hup_lo]
    have hij_succ : i.val + 1 = j.val := by
      have h1 : treeEndpoints D i.succ = treeEndpoints D j.castSucc := by
        rw [treeEndpoints_succ hn, treeEndpoints_castSucc]; linarith
      exact congrArg Fin.val (hD_strict.injective h1)
    have htx1 : cantorToUnitReal n (D.leafTail x) = 1 := by
      have h1 := hx_up
      rw [hxw, cantorToUnitReal_prependWord hn, adicUpper_def] at h1
      have hpos : ((n : ℝ) ^ (D.leafAddr i).length)⁻¹ ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (by linarith)
    have hty0 : cantorToUnitReal n (D.leafTail y) = 0 := by
      have h1 := hy_lo
      rw [hyw, cantorToUnitReal_prependWord hn] at h1
      have hpos : ((n : ℝ) ^ (D.leafAddr j).length)⁻¹ ≠ 0 := by positivity
      exact mul_left_cancel₀ hpos (by linarith)
    have hσ_succ : (σ i).val + 1 = (σ j).val := by
      have hord := ThompsonGroupV.isOrderEquiv_iff.mp hσ
      rw [hord i, hord j, hij_succ]
    have hσ_next : (σ i).val + 1 < R.numLeaves := by rw [hσ_succ]; exact (σ j).isLt
    rw [hgx, hgy, cantorToUnitReal_prependWord hn, cantorToUnitReal_prependWord hn,
      htx1, hty0, mul_one, mul_zero, add_zero, ← adicUpper_def]
    have hstep := adicUpper_leafAddr_eq_adicLower_succ hn R (σ i).val hσ_next
    have hσi_eq : (⟨(σ i).val, (σ i).isLt⟩ : Fin R.numLeaves) = σ i := Fin.eta _ _
    have hσj_eq : (⟨(σ i).val + 1, hσ_next⟩ : Fin R.numLeaves) = σ j := Fin.ext hσ_succ
    rwa [hσi_eq, hσj_eq] at hstep

private lemma cantorToUnit_smul_eq_of_mem_thompsonFn {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {g : ThompsonGroupVn (Fin n)} (hg : g ∈ thompsonFn (Fin n)) {x y : ℕ → Fin n}
    (hxy : cantorToUnit n hn x = cantorToUnit n hn y) :
    cantorToUnit n hn (g • x) = cantorToUnit n hn (g • y) := by
  have hreal : cantorToUnitReal n x = cantorToUnitReal n y := by
    rw [← coe_cantorToUnit hn x, ← coe_cantorToUnit hn y]
    exact congrArg Subtype.val hxy
  apply Subtype.ext
  rw [coe_cantorToUnit hn, coe_cantorToUnit hn]
  exact cantorToUnitReal_smul_eq_of_mem_thompsonFn hn hg hreal

private lemma cantorToCircle_cyclic_adj {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D R : ArityTree (Fin n)} {σ : Fin D.numLeaves ≃ Fin R.numLeaves}
    (hσ : ThompsonGroupV.IsCyclicEquiv σ) (i j : Fin D.numLeaves)
    (hj_mod : j.val = (i.val + 1) % D.numLeaves) :
    (adicUpper n (R.leafAddr (σ i)) : UnitAddCircle) =
      (adicLower n (R.leafAddr (σ j)) : UnitAddCircle) := by
  obtain ⟨k, hk⟩ := ThompsonGroupV.isCyclicEquiv_iff.mp hσ
  have hcard : D.numLeaves = R.numLeaves := by simpa using Fintype.card_congr σ
  have hσj : (σ j).val = ((σ i).val + 1) % R.numLeaves := by
    have h1 := hk i; have h2 := hk j
    have hsum : ((i.val + 1) % D.numLeaves + k) % R.numLeaves =
        ((i.val + k) % R.numLeaves + 1) % R.numLeaves := by
      simp only [← hcard, Nat.mod_add_mod]; congr 1; omega
    rw [hj_mod] at h2
    rw [h2, h1, hsum]
  by_cases hsi : (σ i).val + 1 < R.numLeaves
  · have hσj' : (σ j).val = (σ i).val + 1 := by rw [hσj, Nat.mod_eq_of_lt hsi]
    have hstep := adicUpper_leafAddr_eq_adicLower_succ hn R (σ i).val hsi
    have hσi_eq : (⟨(σ i).val, (σ i).isLt⟩ : Fin R.numLeaves) = σ i := Fin.eta _ _
    have hσj_eq : (⟨(σ i).val + 1, hsi⟩ : Fin R.numLeaves) = σ j := Fin.ext hσj'.symm
    rw [hσi_eq, hσj_eq] at hstep
    exact congrArg ((↑) : ℝ → UnitAddCircle) hstep
  · have hsilast : (σ i).val = R.numLeaves - 1 := by have := (σ i).isLt; omega
    have hσj0 : (σ j).val = 0 := by
      rw [hσj, hsilast, show R.numLeaves - 1 + 1 = R.numLeaves by
        have := R.numLeaves_pos; omega, Nat.mod_self]
    have hif : σ i = ⟨R.numLeaves - 1, Nat.sub_lt R.numLeaves_pos Nat.one_pos⟩ := Fin.ext hsilast
    have hjf : σ j = ⟨0, R.numLeaves_pos⟩ := Fin.ext hσj0
    rw [hif, hjf, adicUpper_leafAddr_last hn R, adicLower_leafAddr_zero R]
    simp

private lemma cantorToCircle_endpoint_glue {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {D R : ArityTree (Fin n)} {σ : Fin D.numLeaves ≃ Fin R.numLeaves}
    (hσ : ThompsonGroupV.IsCyclicEquiv σ) {x y : ℕ → Fin n}
    (hx1 : cantorToUnitReal n x = 1) (hy0 : cantorToUnitReal n y = 0) :
    cantorToCircle n hn (mkTreePair D R σ • x) = cantorToCircle n hn (mkTreePair D R σ • y) := by
  have hx_const : x = fun _ ↦ ⟨n - 1, by omega⟩ := (cantorToUnitReal_eq_one_iff hn).mp hx1
  have hy_const : y = fun _ ↦ 0 := (cantorToUnitReal_eq_zero_iff hn).mp hy0
  let ilast : Fin D.numLeaves := ⟨D.numLeaves - 1, Nat.sub_lt D.numLeaves_pos Nat.one_pos⟩
  let izero : Fin D.numLeaves := ⟨0, D.numLeaves_pos⟩
  have hx_prep : x = PiNat.prependWord (D.leafAddr ilast) (fun _ ↦ ⟨n - 1, by omega⟩) := by
    rw [hx_const]
    refine funext fun m ↦ ?_
    by_cases hm : m < (D.leafAddr ilast).length
    · rw [PiNat.prependWord_apply_of_lt hm]
      exact ((D.eq_maxBranch_of_mem_leafAddr_last (List.getElem_mem hm)).trans <| by
        apply le_antisymm (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt (maxBranch (Fin n)).isLt))
        exact le_maxBranch (⟨n - 1, by omega⟩ : Fin n)).symm
    · rw [PiNat.prependWord_apply_of_le (not_lt.mp hm)]
  have hy_prep : y = PiNat.prependWord (D.leafAddr izero) (fun _ ↦ 0) := by
    rw [hy_const]
    refine funext fun m ↦ ?_
    by_cases hm : m < (D.leafAddr izero).length
    · rw [PiNat.prependWord_apply_of_lt hm]
      exact ((D.eq_minBranch_of_mem_leafAddr_zero (List.getElem_mem hm)).trans <|
        le_antisymm (minBranch_le 0) (Fin.zero_le _)).symm
    · rw [PiNat.prependWord_apply_of_le (not_lt.mp hm)]
  have hgx : mkTreePair D R σ • x =
      PiNat.prependWord (R.leafAddr (σ ilast)) (fun _ ↦ ⟨n - 1, by omega⟩) := by
    conv_lhs => rw [hx_prep, mkTreePair_smul_prependWord]
  have hgy : mkTreePair D R σ • y = PiNat.prependWord (R.leafAddr (σ izero)) (fun _ ↦ 0) := by
    conv_lhs => rw [hy_prep, mkTreePair_smul_prependWord]
  rw [cantorToCircle_apply, cantorToCircle_apply, hgx, hgy, cantorToUnitReal_prependWord hn,
    cantorToUnitReal_prependWord hn, cantorToUnitReal_const_max hn, cantorToUnitReal_zero,
    mul_one, mul_zero, add_zero, ← adicUpper_def]
  exact cantorToCircle_cyclic_adj hn hσ ilast izero <| by
    have hmod : (D.numLeaves - 1 + 1) % D.numLeaves = 0 := by
      rw [show D.numLeaves - 1 + 1 = D.numLeaves by have := D.numLeaves_pos; omega, Nat.mod_self]
    exact hmod.symm

private lemma cantorToCircle_smul_eq_of_mem_thompsonTn {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {g : ThompsonGroupVn (Fin n)} (hg : g ∈ thompsonTn (Fin n)) {x y : ℕ → Fin n}
    (hxy : cantorToCircle n hn x = cantorToCircle n hn y) :
    cantorToCircle n hn (g • x) = cantorToCircle n hn (g • y) := by
  rw [mem_thompsonTn_iff] at hg
  obtain ⟨D, R, σ, hσ, rfl⟩ := hg
  simp only [cantorToCircle_apply] at hxy ⊢
  have hx0 : 0 ≤ cantorToUnitReal n x := cantorToUnitReal_nonneg n x
  have hx1 : cantorToUnitReal n x ≤ 1 := cantorToUnitReal_le_one hn x
  have hy0 : 0 ≤ cantorToUnitReal n y := cantorToUnitReal_nonneg n y
  have hy1 : cantorToUnitReal n y ≤ 1 := cantorToUnitReal_le_one hn y
  have hcases : cantorToUnitReal n x = cantorToUnitReal n y ∨
      (cantorToUnitReal n x = 1 ∧ cantorToUnitReal n y = 0) ∨
      (cantorToUnitReal n x = 0 ∧ cantorToUnitReal n y = 1) := by
    rcases eq_or_lt_of_le hx1 with hx_eq1 | hx_lt1 <;>
        rcases eq_or_lt_of_le hy1 with hy_eq1 | hy_lt1
    · exact Or.inl (hx_eq1.trans hy_eq1.symm)
    · have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
      have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
      have hymem : cantorToUnitReal n y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy0, by simpa using hy_lt1⟩
      have hx_circ : (cantorToUnitReal n x : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) :=
        congrArg ((↑) : ℝ → UnitAddCircle) hx_eq1
      have hy_eq0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0mem hymem).mp
        (h10.symm.trans (hx_circ.symm.trans hxy))
      exact Or.inr (Or.inl ⟨hx_eq1, hy_eq0.symm⟩)
    · have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
      have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
      have hxmem : cantorToUnitReal n x ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hx0, by simpa using hx_lt1⟩
      have hy_circ : (cantorToUnitReal n y : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) :=
        congrArg ((↑) : ℝ → UnitAddCircle) hy_eq1
      have hx_eq0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hxmem h0mem).mp
        ((hxy.trans hy_circ).trans h10)
      exact Or.inr (Or.inr ⟨hx_eq0, hy_eq1⟩)
    · exact Or.inl ((AddCircle.coe_eq_coe_iff_of_mem_Ico
        ⟨hx0, by simpa using hx_lt1⟩ ⟨hy0, by simpa using hy_lt1⟩).mp hxy)
  rcases hcases with heq | ⟨hx_eq1, hy_eq0⟩ | ⟨hx_eq0, hy_eq1⟩
  · let i := D.leafIdx x; let j := D.leafIdx y
    wlog hij : i ≤ j generalizing x y with H
    · exact (H hxy.symm hy0 hy1 hx0 hx1 heq.symm (le_of_not_ge hij)).symm
    have hxw : x = PiNat.prependWord (D.leafAddr i) (D.leafTail x) :=
      (D.prependWord_leafAddr_leafTail x).symm
    have hyw : y = PiNat.prependWord (D.leafAddr j) (D.leafTail y) :=
      (D.prependWord_leafAddr_leafTail y).symm
    have hgx : mkTreePair D R σ • x = PiNat.prependWord (R.leafAddr (σ i)) (D.leafTail x) := by
      conv_lhs => rw [hxw, mkTreePair_smul_prependWord]
    have hgy : mkTreePair D R σ • y = PiNat.prependWord (R.leafAddr (σ j)) (D.leafTail y) := by
      conv_lhs => rw [hyw, mkTreePair_smul_prependWord]
    rcases eq_or_lt_of_le hij with heq_ij | hlt_ij
    · have htx_eq : cantorToUnitReal n (D.leafTail x) = cantorToUnitReal n (D.leafTail y) := by
        have h1 := heq
        rw [hxw, hyw, heq_ij, cantorToUnitReal_prependWord hn,
          cantorToUnitReal_prependWord hn] at h1
        have hpos : ((n : ℝ) ^ (D.leafAddr j).length)⁻¹ ≠ 0 := by positivity
        exact mul_left_cancel₀ hpos (by linarith)
      rw [hgx, hgy, heq_ij, cantorToUnitReal_prependWord hn, cantorToUnitReal_prependWord hn,
        htx_eq]
    · have hD_strict := strictMono_treeEndpoints hn D
      have hup_lo : adicUpper n (D.leafAddr i) ≤ adicLower n (D.leafAddr j) := by
        rw [← treeEndpoints_succ hn D i, ← treeEndpoints_castSucc D j]
        exact hD_strict.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hlt_ij)
      have hxm :=
        cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn (D.mem_wordCylinder_leafAddr_leafIdx x)
      have hym :=
        cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn (D.mem_wordCylinder_leafAddr_leafIdx y)
      have hx_up : cantorToUnitReal n x = adicUpper n (D.leafAddr i) := by
        change cantorToUnitReal n x = adicUpper n (D.leafAddr (D.leafIdx x))
        linarith [hxm.2, hym.1, heq, hup_lo]
      have hy_lo : cantorToUnitReal n y = adicLower n (D.leafAddr j) := by
        change cantorToUnitReal n y = adicLower n (D.leafAddr (D.leafIdx y))
        linarith [hxm.2, hym.1, heq, hup_lo]
      have hij_succ : i.val + 1 = j.val := by
        have h1 : treeEndpoints D i.succ = treeEndpoints D j.castSucc := by
          rw [treeEndpoints_succ hn, treeEndpoints_castSucc]; linarith
        exact congrArg Fin.val (hD_strict.injective h1)
      have htx1 : cantorToUnitReal n (D.leafTail x) = 1 := by
        have h1 := hx_up
        rw [hxw, cantorToUnitReal_prependWord hn, adicUpper_def] at h1
        have hpos : ((n : ℝ) ^ (D.leafAddr i).length)⁻¹ ≠ 0 := by positivity
        exact mul_left_cancel₀ hpos (by linarith)
      have hty0 : cantorToUnitReal n (D.leafTail y) = 0 := by
        have h1 := hy_lo
        rw [hyw, cantorToUnitReal_prependWord hn] at h1
        have hpos : ((n : ℝ) ^ (D.leafAddr j).length)⁻¹ ≠ 0 := by positivity
        exact mul_left_cancel₀ hpos (by linarith)
      rw [hgx, hgy, cantorToUnitReal_prependWord hn, cantorToUnitReal_prependWord hn,
        htx1, hty0, mul_one, mul_zero, add_zero, ← adicUpper_def]
      exact cantorToCircle_cyclic_adj hn hσ i j <| by
        rw [hij_succ, Nat.mod_eq_of_lt j.isLt]
  · simpa only [cantorToCircle_apply] using cantorToCircle_endpoint_glue hn hσ hx_eq1 hy_eq0
  · simpa only [cantorToCircle_apply] using (cantorToCircle_endpoint_glue hn hσ hy_eq1 hx_eq0).symm

private noncomputable def intervalToMap {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonFn (Fin n)) : C(unitInterval, unitInterval) :=
  let q : C(ℕ → Fin n, unitInterval) := ⟨cantorToUnit n hn, continuous_cantorToUnit hn⟩
  let hq : Topology.IsQuotientMap ⇑q := isQuotientMap_cantorToUnit hn
  let fTo : C(ℕ → Fin n, unitInterval) :=
    ⟨fun x ↦ cantorToUnit n hn (g.val • x),
      (continuous_cantorToUnit hn).comp (g.val : (ℕ → Fin n) ≃ₜ (ℕ → Fin n)).continuous⟩
  hq.lift fTo fun _ _ hxy ↦ cantorToUnit_smul_eq_of_mem_thompsonFn hn g.property hxy

private lemma intervalToMap_cantorToUnit {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonFn (Fin n)) (x : ℕ → Fin n) :
    intervalToMap hn g (cantorToUnit n hn x) = cantorToUnit n hn (g.val • x) := by
  let q : C(ℕ → Fin n, unitInterval) := ⟨cantorToUnit n hn, continuous_cantorToUnit hn⟩
  let hq : Topology.IsQuotientMap ⇑q := isQuotientMap_cantorToUnit hn
  let fTo : C(ℕ → Fin n, unitInterval) :=
    ⟨fun y ↦ cantorToUnit n hn (g.val • y),
      (continuous_cantorToUnit hn).comp (g.val : (ℕ → Fin n) ≃ₜ (ℕ → Fin n)).continuous⟩
  have hfac : Function.FactorsThrough ⇑fTo ⇑q :=
    fun _ _ hxy ↦ cantorToUnit_smul_eq_of_mem_thompsonFn hn g.property hxy
  exact congrFun (congrArg ContinuousMap.toFun (hq.lift_comp fTo hfac)) x

private noncomputable def intervalMapOfMem {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonFn (Fin n)) : unitInterval ≃ₜ unitInterval where
  toFun := intervalToMap hn g
  invFun := intervalToMap hn g⁻¹
  left_inv t := by
    obtain ⟨x, rfl⟩ := surjective_cantorToUnit hn t
    rw [intervalToMap_cantorToUnit, intervalToMap_cantorToUnit, Subgroup.coe_inv, inv_smul_smul]
  right_inv t := by
    obtain ⟨x, rfl⟩ := surjective_cantorToUnit hn t
    rw [intervalToMap_cantorToUnit, intervalToMap_cantorToUnit, Subgroup.coe_inv, smul_inv_smul]
  continuous_toFun := (intervalToMap hn g).continuous
  continuous_invFun := (intervalToMap hn g⁻¹).continuous

private lemma intervalMapOfMem_cantorToUnit {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonFn (Fin n)) (x : ℕ → Fin n) :
    intervalMapOfMem hn g (cantorToUnit n hn x) = cantorToUnit n hn (g.val • x) :=
  intervalToMap_cantorToUnit hn g x

/-- Group homomorphism embedding `ThompsonGroupVn.thompsonFn (Fin n)` into
`unitInterval ≃ₜ unitInterval`. -/
noncomputable def intervalHomeomorph {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    thompsonFn (Fin n) →* (unitInterval ≃ₜ unitInterval) where
  toFun := intervalMapOfMem hn
  map_one' := Homeomorph.ext fun t ↦ by
    obtain ⟨x, rfl⟩ := surjective_cantorToUnit hn t
    rw [intervalMapOfMem_cantorToUnit]
    simp
  map_mul' g₁ g₂ := Homeomorph.ext fun t ↦ by
    obtain ⟨x, rfl⟩ := surjective_cantorToUnit hn t
    simp only [Homeomorph.mul_apply, intervalMapOfMem_cantorToUnit, Subgroup.coe_mul, mul_smul]

/-- Action of `ThompsonGroupVn.intervalHomeomorph` on `cantorToUnit`. -/
@[simp] theorem intervalHomeomorph_cantorToUnit {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonFn (Fin n)) (x : ℕ → Fin n) :
    intervalHomeomorph hn g (cantorToUnit n hn x) = cantorToUnit n hn (g.val • x) :=
  intervalMapOfMem_cantorToUnit hn g x

private noncomputable def circleToMap {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonTn (Fin n)) : C(UnitAddCircle, UnitAddCircle) :=
  let q : C(ℕ → Fin n, UnitAddCircle) := ⟨cantorToCircle n hn, continuous_cantorToCircle hn⟩
  let hq : Topology.IsQuotientMap ⇑q := isQuotientMap_cantorToCircle hn
  let fTo : C(ℕ → Fin n, UnitAddCircle) :=
    ⟨fun x ↦ cantorToCircle n hn (g.val • x),
      (continuous_cantorToCircle hn).comp (g.val : (ℕ → Fin n) ≃ₜ (ℕ → Fin n)).continuous⟩
  hq.lift fTo fun _ _ hxy ↦ cantorToCircle_smul_eq_of_mem_thompsonTn hn g.property hxy

private lemma circleToMap_cantorToCircle {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonTn (Fin n)) (x : ℕ → Fin n) :
    circleToMap hn g (cantorToCircle n hn x) = cantorToCircle n hn (g.val • x) := by
  let q : C(ℕ → Fin n, UnitAddCircle) := ⟨cantorToCircle n hn, continuous_cantorToCircle hn⟩
  let hq : Topology.IsQuotientMap ⇑q := isQuotientMap_cantorToCircle hn
  let fTo : C(ℕ → Fin n, UnitAddCircle) :=
    ⟨fun y ↦ cantorToCircle n hn (g.val • y),
      (continuous_cantorToCircle hn).comp (g.val : (ℕ → Fin n) ≃ₜ (ℕ → Fin n)).continuous⟩
  have hfac : Function.FactorsThrough ⇑fTo ⇑q :=
    fun _ _ hxy ↦ cantorToCircle_smul_eq_of_mem_thompsonTn hn g.property hxy
  exact congrFun (congrArg ContinuousMap.toFun (hq.lift_comp fTo hfac)) x

private noncomputable def circleMapOfMem {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonTn (Fin n)) : UnitAddCircle ≃ₜ UnitAddCircle where
  toFun := circleToMap hn g
  invFun := circleToMap hn g⁻¹
  left_inv z := by
    obtain ⟨x, rfl⟩ := surjective_cantorToCircle hn z
    rw [circleToMap_cantorToCircle, circleToMap_cantorToCircle, Subgroup.coe_inv, inv_smul_smul]
  right_inv z := by
    obtain ⟨x, rfl⟩ := surjective_cantorToCircle hn z
    rw [circleToMap_cantorToCircle, circleToMap_cantorToCircle, Subgroup.coe_inv, smul_inv_smul]
  continuous_toFun := (circleToMap hn g).continuous
  continuous_invFun := (circleToMap hn g⁻¹).continuous

private lemma circleMapOfMem_cantorToCircle {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonTn (Fin n)) (x : ℕ → Fin n) :
    circleMapOfMem hn g (cantorToCircle n hn x) = cantorToCircle n hn (g.val • x) :=
  circleToMap_cantorToCircle hn g x

/-- Group homomorphism embedding `ThompsonGroupVn.thompsonTn (Fin n)` into
`UnitAddCircle ≃ₜ UnitAddCircle`. -/
noncomputable def circleHomeomorph {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    thompsonTn (Fin n) →* (UnitAddCircle ≃ₜ UnitAddCircle) where
  toFun := circleMapOfMem hn
  map_one' := Homeomorph.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := surjective_cantorToCircle hn z
    rw [circleMapOfMem_cantorToCircle]
    simp
  map_mul' g₁ g₂ := Homeomorph.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := surjective_cantorToCircle hn z
    simp only [Homeomorph.mul_apply, circleMapOfMem_cantorToCircle, Subgroup.coe_mul, mul_smul]

/-- Action of `ThompsonGroupVn.circleHomeomorph` on `cantorToCircle`. -/
theorem circleHomeomorph_cantorToCircle {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (g : thompsonTn (Fin n)) (x : ℕ → Fin n) :
    circleHomeomorph hn g (cantorToCircle n hn x) = cantorToCircle n hn (g.val • x) :=
  circleMapOfMem_cantorToCircle hn g x

private lemma eq_one_of_forall_cantorToCircle_smul_eq {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {g : ThompsonGroupVn (Fin n)}
    (hg : ∀ x : ℕ → Fin n, cantorToCircle n hn (g • x) = cantorToCircle n hn x) : g = 1 := by
  obtain ⟨D, R, σ, hσ⟩ := exists_mkTreePair g
  let d1 : Fin n := ⟨1, by omega⟩
  let Dset : Set (ℕ → Fin n) :=
    {x | (∀ N : ℕ, ∃ j ≥ N, x j = 0) ∧ (∀ N : ℕ, ∃ j ≥ N, x j = d1)}
  have hdense : Dense Dset := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x₀, hx₀⟩ := hUne
    rw [isOpen_pi_iff] at hU
    obtain ⟨s, t, hst_mem, hst_sub⟩ := hU x₀ hx₀
    let K : ℕ := s.sup id + 1
    let x : ℕ → Fin n := fun j ↦ if j < K then x₀ j else if j % 2 = 0 then 0 else d1
    refine ⟨x, hst_sub fun a ha ↦ ?_, ⟨fun N ↦ ?_, fun N ↦ ?_⟩⟩
    · have haK : a < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
      simpa [x, haK] using (hst_mem a ha).2
    · refine ⟨2 * (N + K), by omega, ?_⟩
      have hge : ¬ (2 * (N + K) < K) := by omega
      simp [x, hge]
    · refine ⟨2 * (N + K) + 1, by omega, ?_⟩
      have hge : ¬ (2 * (N + K) + 1 < K) := by omega
      have hmod : (2 * (N + K) + 1) % 2 ≠ 0 := by omega
      simp [x, hge]
  have hsmul_mem : ∀ x ∈ Dset, (g • x) ∈ Dset := fun x hx ↦ by
    rw [← hσ]
    let i := D.leafIdx x
    let L₁ := (D.leafAddr i).length
    let L₂ := (R.leafAddr (σ i)).length
    have hgx : mkTreePair D R σ • x = PiNat.prependWord (R.leafAddr (σ i)) (D.leafTail x) := by
      conv_lhs => rw [← D.prependWord_leafAddr_leafTail x, mkTreePair_smul_prependWord]
    have htail : ∀ m : ℕ, D.leafTail x m = x (L₁ + m) := fun m ↦ by
      have h := congrFun (D.prependWord_leafAddr_leafTail x) (L₁ + m)
      rw [← PiNat.prependWord_apply_length_add (D.leafAddr (D.leafIdx x)) (D.leafTail x) m]
      exact h
    rw [hgx]
    constructor
    · intro N
      obtain ⟨j, hjge, hj0⟩ := hx.1 (N + L₁)
      refine ⟨L₂ + (j - L₁), by omega, ?_⟩
      rw [PiNat.prependWord_apply_length_add, htail, show L₁ + (j - L₁) = j by omega, hj0]
    · intro N
      obtain ⟨j, hjge, hj1⟩ := hx.2 (N + L₁)
      refine ⟨L₂ + (j - L₁), by omega, ?_⟩
      rw [PiNat.prependWord_apply_length_add, htail, show L₁ + (j - L₁) = j by omega, hj1]
  have hmem_Ico : ∀ y ∈ Dset, cantorToUnitReal n y ∈ Set.Ico (0 : ℝ) (0 + 1) := fun y hy ↦ by
    rw [zero_add]
    refine ⟨cantorToUnitReal_nonneg n y, lt_of_le_of_ne (cantorToUnitReal_le_one hn y) ?_⟩
    intro h1
    have hy1 := (cantorToUnitReal_eq_one_iff hn).mp h1
    obtain ⟨j, _, hj0⟩ := hy.1 0
    have := congrFun hy1 j
    rw [hj0] at this
    have hval := congrArg Fin.val this
    simp only [Fin.val_zero] at hval
    omega
  have hfreq_ne0 : ∀ y ∈ Dset, ∀ N : ℕ, ∃ j ≥ N, y j ≠ 0 := fun y hy N ↦ by
    obtain ⟨j, hjge, hj1⟩ := hy.2 N
    refine ⟨j, hjge, fun h0 ↦ ?_⟩
    rw [hj1] at h0
    have hval := congrArg Fin.val h0
    simp only [Fin.val_zero, d1] at hval
    omega
  have heq_on : Set.EqOn (fun x : ℕ → Fin n ↦ g • x) id Dset := fun x hx ↦ by
    have hcirc : cantorToCircle n hn (g • x) = cantorToCircle n hn x := hg x
    simp only [cantorToCircle_apply] at hcirc
    have hreal : cantorToUnitReal n (g • x) = cantorToUnitReal n x :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem_Ico _ (hsmul_mem x hx))
        (hmem_Ico x hx)).mp hcirc
    exact eq_of_cantorToUnitReal_eq_of_frequently_ne_zero hn hreal
      (hfreq_ne0 _ (hsmul_mem x hx)) (hfreq_ne0 x hx)
  have hcont : Continuous fun x : ℕ → Fin n ↦ g • x :=
    (g : (ℕ → Fin n) ≃ₜ (ℕ → Fin n)).continuous
  have hfun : (fun x : ℕ → Fin n ↦ g • x) = id := hcont.ext_on hdense continuous_id heq_on
  apply Subtype.ext; apply Homeomorph.ext
  exact congrFun hfun

/-- Injectivity of `ThompsonGroupVn.intervalHomeomorph`. -/
theorem intervalHomeomorph_injective {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    Function.Injective (intervalHomeomorph hn) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply Subtype.ext
  refine eq_one_of_forall_cantorToCircle_smul_eq hn fun x ↦ ?_
  have ht := congrArg (fun f : unitInterval ≃ₜ unitInterval ↦ (f (cantorToUnit n hn x) : ℝ)) hg
  simp only [intervalHomeomorph_cantorToUnit, Homeomorph.one_apply, coe_cantorToUnit] at ht
  simp only [cantorToCircle_apply, ht]

/-- Injectivity of `ThompsonGroupVn.circleHomeomorph`. -/
theorem circleHomeomorph_injective {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    Function.Injective (circleHomeomorph hn) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply Subtype.ext
  refine eq_one_of_forall_cantorToCircle_smul_eq hn fun x ↦ ?_
  have hz := congrArg (fun f : UnitAddCircle ≃ₜ UnitAddCircle ↦ f (cantorToCircle n hn x)) hg
  simpa only [circleHomeomorph_cantorToCircle, Homeomorph.one_apply] using hz

private lemma unitInterval_affine_formula {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (D R : ArityTree (Fin n)) (i : Fin D.numLeaves) (j : Fin R.numLeaves)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) (hσi : σ i = j)
    (t : ℝ) (ht : t ∈ Set.Icc (adicLower n (D.leafAddr i)) (adicUpper n (D.leafAddr i))) :
    ∃ x : ℕ → Fin n,
      cantorToUnitReal n x = t ∧
      cantorToUnitReal n (mkTreePair D R σ • x) =
        adicLower n (R.leafAddr j) +
          ((adicUpper n (R.leafAddr j) - adicLower n (R.leafAddr j)) /
            (adicUpper n (D.leafAddr i) - adicLower n (D.leafAddr i))) *
            (t - adicLower n (D.leafAddr i)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  let w := D.leafAddr i
  let w' := R.leafAddr j
  have hpow : (0 : ℝ) < (n : ℝ) ^ w.length := pow_pos hn0 _
  let s : ℝ := (t - adicLower n w) * (n : ℝ) ^ w.length
  have hs0 : 0 ≤ s := mul_nonneg (sub_nonneg.mpr ht.1) hpow.le
  have hs1 : s ≤ 1 := by
    have hdiff : t - adicLower n w ≤ ((n : ℝ) ^ w.length)⁻¹ := by
      have := ht.2
      rw [adicUpper_def] at this
      linarith
    calc s = (t - adicLower n w) * (n : ℝ) ^ w.length := rfl
      _ ≤ ((n : ℝ) ^ w.length)⁻¹ * (n : ℝ) ^ w.length := by gcongr
      _ = 1 := inv_mul_cancel₀ hpow.ne'
  obtain ⟨y, hy⟩ := surjective_cantorToUnit hn ⟨s, hs0, hs1⟩
  have hys : cantorToUnitReal n y = s := by
    rw [← coe_cantorToUnit hn y]
    exact congrArg Subtype.val hy
  refine ⟨PiNat.prependWord w y, ?_, ?_⟩
  · rw [cantorToUnitReal_prependWord hn, hys]
    dsimp only [s, w]
    field_simp [hpow.ne']; ring
  · rw [mkTreePair_smul_prependWord, hσi, cantorToUnitReal_prependWord hn, hys]
    have hpow' : (n : ℝ) ^ w'.length ≠ 0 := pow_ne_zero _ hn0.ne'
    simp only [adicUpper_def, add_sub_cancel_left]
    dsimp only [s, w, w']
    field_simp [hpow.ne', hpow']

/-- The image of `intervalHomeomorph hn` consists precisely of all $n$-adic piecewise-linear
homeomorphisms of `unitInterval`. -/
theorem mem_range_intervalHomeomorph_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (f : unitInterval ≃ₜ unitInterval) :
    f ∈ Set.range (intervalHomeomorph hn) ↔ IsNAdicPLInterval n f := by
  have : Nontrivial (Fin n) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [mem_thompsonFn_iff] at hg
    rcases hg with ⟨D, R, σ, hσ, rfl⟩
    have hcard : D.numLeaves = R.numLeaves := by simpa using Fintype.card_congr σ
    let a := treeEndpoints D
    let b : Fin (D.numLeaves + 1) → ℝ := fun k ↦ treeEndpoints R ⟨k.val, by omega⟩
    have ha : IsNAdicSubdiv n D.numLeaves a := isNAdicSubdiv_treeEndpoints hn D
    have hb : IsNAdicSubdiv n D.numLeaves b := by
      have hbR := isNAdicSubdiv_treeEndpoints hn R
      rw [isNAdicSubdiv_def] at hbR ⊢
      rcases hbR with ⟨_, hb0, hbM, hbstrict, hbadic⟩
      refine ⟨D.numLeaves_pos, ?_, ?_, ?_, fun i ↦ ?_⟩
      · simpa [b] using hb0
      · have : (⟨D.numLeaves, by omega⟩ : Fin (R.numLeaves + 1)) =
            ⟨R.numLeaves, Nat.lt_succ_self R.numLeaves⟩ := Fin.ext hcard
        simp [b, this, hbM]
      · intro p q hpq; exact hbstrict (Fin.mk_lt_mk.mpr hpq)
      · obtain ⟨k, ℓ, h1, h2⟩ := hbadic ⟨i.val, hcard ▸ i.isLt⟩
        exact ⟨k, ℓ, h1, h2⟩
    refine ⟨D.numLeaves, a, b, ha, hb, fun i t ht ↦ ?_⟩
    have hord := ThompsonGroupV.isOrderEquiv_iff.mp hσ
    let j : Fin R.numLeaves := ⟨i.val, hcard ▸ i.isLt⟩
    have hσi : σ i = j := Fin.ext (hord i)
    have ht_adic : (t : ℝ) ∈ Set.Icc (adicLower n (D.leafAddr i)) (adicUpper n (D.leafAddr i)) := by
      simpa [a, treeEndpoints_castSucc, treeEndpoints_succ hn] using ht
    obtain ⟨x, hx_t, hx_img⟩ := unitInterval_affine_formula hn D R i j σ hσi (t : ℝ) ht_adic
    have htx : cantorToUnit n hn x = t := Subtype.ext (by rw [coe_cantorToUnit]; exact hx_t)
    let g' : thompsonFn (Fin n) := ⟨mkTreePair D R σ, mkTreePair_mem_thompsonFn_iff.mpr hσ⟩
    calc (intervalHomeomorph hn g' t : ℝ)
        = (intervalHomeomorph hn g' (cantorToUnit n hn x) : ℝ) := by rw [htx]
      _ = cantorToUnitReal n (mkTreePair D R σ • x) := by
          rw [intervalHomeomorph_cantorToUnit, coe_cantorToUnit]
      _ = _ := by
          rw [hx_img]
          have ha0 : a i.castSucc = adicLower n (D.leafAddr i) := treeEndpoints_castSucc D i
          have ha1 : a i.succ = adicUpper n (D.leafAddr i) := treeEndpoints_succ hn D i
          have hb0 : b i.castSucc = adicLower n (R.leafAddr j) := treeEndpoints_castSucc R j
          have hb1 : b i.succ = adicUpper n (R.leafAddr j) := by
            change treeEndpoints R (⟨i.val + 1, by omega⟩ : Fin (R.numLeaves + 1)) = _
            exact treeEndpoints_succ hn R j
          rw [ha0, ha1, hb0, hb1]
  · rintro ⟨M, a, b, ha, hb, hf⟩
    obtain ⟨D, hD, haD⟩ := exists_tree_of_isNAdicSubdiv hn ha
    obtain ⟨R, hR, hbR⟩ := exists_tree_of_isNAdicSubdiv hn hb
    let σ : Fin D.numLeaves ≃ Fin R.numLeaves := finCongr (hD.trans hR.symm)
    have hσ : ThompsonGroupV.IsOrderEquiv σ :=
      ThompsonGroupV.isOrderEquiv_iff.mpr fun i ↦ rfl
    refine ⟨⟨mkTreePair D R σ, mkTreePair_mem_thompsonFn_iff.mpr hσ⟩,
      Homeomorph.ext fun t ↦ Subtype.ext ?_⟩
    obtain ⟨x, rfl⟩ := surjective_cantorToUnit hn t
    let i := D.leafIdx x
    let iM : Fin M := ⟨i.val, hD ▸ i.isLt⟩
    have hmem_adic :
        (cantorToUnit n hn x : ℝ) ∈
          Set.Icc (adicLower n (D.leafAddr i)) (adicUpper n (D.leafAddr i)) := by
      rw [coe_cantorToUnit]
      exact cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn (D.mem_wordCylinder_leafAddr_leafIdx x)
    have ha_lo : a iM.castSucc = adicLower n (D.leafAddr i) := by
      have h1 := haD i.castSucc
      rw [treeEndpoints_castSucc] at h1
      exact h1.symm
    have ha_hi : a iM.succ = adicUpper n (D.leafAddr i) := by
      have h1 := haD i.succ
      rw [treeEndpoints_succ hn] at h1
      exact h1.symm
    have hb_lo : b iM.castSucc = adicLower n (R.leafAddr (σ i)) := by
      have h1 := hbR (σ i).castSucc
      rw [treeEndpoints_castSucc] at h1
      exact h1.symm
    have hb_hi : b iM.succ = adicUpper n (R.leafAddr (σ i)) := by
      have h1 := hbR (σ i).succ
      rw [treeEndpoints_succ hn] at h1
      exact h1.symm
    have hmem_a : (cantorToUnit n hn x : ℝ) ∈ Set.Icc (a iM.castSucc) (a iM.succ) := by
      rwa [ha_lo, ha_hi]
    have hfx := hf iM (cantorToUnit n hn x) hmem_a
    rw [intervalHomeomorph_cantorToUnit, coe_cantorToUnit, hfx, ha_lo, ha_hi, hb_lo, hb_hi]
    have hxw : x = PiNat.prependWord (D.leafAddr i) (D.leafTail x) :=
      (D.prependWord_leafAddr_leafTail x).symm
    have hgx : mkTreePair D R σ • x = PiNat.prependWord (R.leafAddr (σ i)) (D.leafTail x) := by
      conv_lhs => rw [hxw, mkTreePair_smul_prependWord]
    have hn0 : (0 : ℝ) < n := by positivity
    have hpow1 : (n : ℝ) ^ (D.leafAddr i).length ≠ 0 := pow_ne_zero _ hn0.ne'
    have hpow2 : (n : ℝ) ^ (R.leafAddr (σ i)).length ≠ 0 := pow_ne_zero _ hn0.ne'
    conv_lhs =>
      rw [show (⟨mkTreePair D R σ, mkTreePair_mem_thompsonFn_iff.mpr hσ⟩ : thompsonFn (Fin n)).val =
          mkTreePair D R σ from rfl,
        hgx, cantorToUnitReal_prependWord hn]
    conv_rhs => rw [coe_cantorToUnit, hxw, cantorToUnitReal_prependWord hn]
    simp only [adicUpper_def, add_sub_cancel_left]
    field_simp [hpow1, hpow2]

/-- The image of `circleHomeomorph hn` consists precisely of all $n$-adic piecewise-linear
homeomorphisms of `UnitAddCircle`. -/
theorem mem_range_circleHomeomorph_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    f ∈ Set.range (circleHomeomorph hn) ↔ IsNAdicPLCircle n f := by
  have : Nontrivial (Fin n) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [mem_thompsonTn_iff] at hg
    rcases hg with ⟨D, R, σ, hσ, rfl⟩
    have hcard : D.numLeaves = R.numLeaves := by simpa using Fintype.card_congr σ
    let a := treeEndpoints D
    let b : Fin (D.numLeaves + 1) → ℝ := fun k ↦ treeEndpoints R ⟨k.val, by omega⟩
    have ha : IsNAdicSubdiv n D.numLeaves a := isNAdicSubdiv_treeEndpoints hn D
    have hb : IsNAdicSubdiv n D.numLeaves b := by
      have hbR := isNAdicSubdiv_treeEndpoints hn R
      rw [isNAdicSubdiv_def] at hbR ⊢
      rcases hbR with ⟨_, hb0, hbM, hbstrict, hbadic⟩
      refine ⟨D.numLeaves_pos, ?_, ?_, ?_, fun i ↦ ?_⟩
      · simpa [b] using hb0
      · have : (⟨D.numLeaves, by omega⟩ : Fin (R.numLeaves + 1)) =
            ⟨R.numLeaves, Nat.lt_succ_self R.numLeaves⟩ := Fin.ext hcard
        simp [b, this, hbM]
      · intro p q hpq; exact hbstrict (Fin.mk_lt_mk.mpr hpq)
      · obtain ⟨k, ℓ, h1, h2⟩ := hbadic ⟨i.val, hcard ▸ i.isLt⟩
        exact ⟨k, ℓ, h1, h2⟩
    let σ' : Equiv.Perm (Fin D.numLeaves) := σ.trans (finCongr hcard.symm)
    refine ⟨D.numLeaves, a, b, σ', ha, hb, fun i t ht ↦ ?_⟩
    let j : Fin R.numLeaves := σ i
    have hσi : σ i = j := rfl
    have ht_adic : t ∈ Set.Icc (adicLower n (D.leafAddr i)) (adicUpper n (D.leafAddr i)) := by
      simpa [a, treeEndpoints_castSucc, treeEndpoints_succ hn] using ht
    obtain ⟨x, hx_t, hx_img⟩ := unitInterval_affine_formula hn D R i j σ hσi t ht_adic
    have hcx : cantorToCircle n hn x = (t : UnitAddCircle) := by
      rw [cantorToCircle_apply, hx_t]
    let g' : thompsonTn (Fin n) := ⟨mkTreePair D R σ, mkTreePair_mem_thompsonTn_iff.mpr hσ⟩
    calc circleHomeomorph hn g' (t : UnitAddCircle)
        = circleHomeomorph hn g' (cantorToCircle n hn x) := by rw [hcx]
      _ = (cantorToUnitReal n (mkTreePair D R σ • x) : UnitAddCircle) := by
          rw [circleHomeomorph_cantorToCircle, cantorToCircle_apply]
      _ = _ := by
          rw [hx_img]
          have ha0 : a i.castSucc = adicLower n (D.leafAddr i) := treeEndpoints_castSucc D i
          have ha1 : a i.succ = adicUpper n (D.leafAddr i) := treeEndpoints_succ hn D i
          have hb0 : b (σ' i).castSucc = adicLower n (R.leafAddr j) :=
            treeEndpoints_castSucc R j
          have hb1 : b (σ' i).succ = adicUpper n (R.leafAddr j) := by
            change treeEndpoints R (⟨(σ i).val + 1, by omega⟩ : Fin (R.numLeaves + 1)) = _
            exact treeEndpoints_succ hn R j
          rw [ha0, ha1, hb0, hb1]
  · rintro ⟨M, a, b, σ, ha, hb, hf⟩
    have hσ_cyc := isCyclicEquiv_of_isNAdicPLCircle ha hb hf
    obtain ⟨D, hD, haD⟩ := exists_tree_of_isNAdicSubdiv hn ha
    obtain ⟨R, hR, hbR⟩ := exists_tree_of_isNAdicSubdiv hn hb
    let τ : Fin D.numLeaves ≃ Fin R.numLeaves :=
      (finCongr hD).trans (σ.trans (finCongr hR.symm))
    have hτ : ThompsonGroupV.IsCyclicEquiv τ := by
      rw [ThompsonGroupV.isCyclicEquiv_iff] at hσ_cyc ⊢
      obtain ⟨k, hk⟩ := hσ_cyc
      refine ⟨k, fun i ↦ ?_⟩
      let iM : Fin M := ⟨i.val, hD ▸ i.isLt⟩
      have hcast : Fin.cast hD i = iM := Fin.ext rfl
      have hi_app : (τ i : ℕ) = (σ iM : ℕ) := by simp [τ, hcast]
      simpa [hi_app, hD, hR] using hk iM
    refine ⟨⟨mkTreePair D R τ, mkTreePair_mem_thompsonTn_iff.mpr hτ⟩, Homeomorph.ext fun z ↦ ?_⟩
    obtain ⟨x, rfl⟩ := surjective_cantorToCircle hn z
    let i := D.leafIdx x
    let iM : Fin M := ⟨i.val, hD ▸ i.isLt⟩
    have hmem_adic :
        cantorToUnitReal n x ∈
          Set.Icc (adicLower n (D.leafAddr i)) (adicUpper n (D.leafAddr i)) :=
      cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn (D.mem_wordCylinder_leafAddr_leafIdx x)
    have ha_lo : a iM.castSucc = adicLower n (D.leafAddr i) := by
      have h1 := haD i.castSucc; rw [treeEndpoints_castSucc] at h1; exact h1.symm
    have ha_hi : a iM.succ = adicUpper n (D.leafAddr i) := by
      have h1 := haD i.succ; rw [treeEndpoints_succ hn] at h1; exact h1.symm
    have hb_lo : b (σ iM).castSucc = adicLower n (R.leafAddr (τ i)) := by
      have h1 := hbR (τ i).castSucc; rw [treeEndpoints_castSucc] at h1
      have hcast : Fin.cast hD i = iM := Fin.ext rfl
      have hidx : (⟨(τ i).castSucc.val, by omega⟩ : Fin (M + 1)) = (σ iM).castSucc :=
        Fin.ext (by simp [τ, hcast, iM])
      rw [hidx] at h1
      exact h1.symm
    have hb_hi : b (σ iM).succ = adicUpper n (R.leafAddr (τ i)) := by
      have h1 := hbR (τ i).succ; rw [treeEndpoints_succ hn] at h1
      have hcast : Fin.cast hD i = iM := Fin.ext rfl
      have hidx : (⟨(τ i).succ.val, by omega⟩ : Fin (M + 1)) = (σ iM).succ :=
        Fin.ext (by simp [τ, hcast, iM])
      rw [hidx] at h1
      exact h1.symm
    have hmem_a : cantorToUnitReal n x ∈ Set.Icc (a iM.castSucc) (a iM.succ) := by
      rwa [ha_lo, ha_hi]
    have hfx := hf iM (cantorToUnitReal n x) hmem_a
    rw [circleHomeomorph_cantorToCircle, cantorToCircle_apply, cantorToCircle_apply, hfx,
      ha_lo, ha_hi, hb_lo, hb_hi]
    refine congrArg ((↑) : ℝ → UnitAddCircle) ?_
    have hxw : x = PiNat.prependWord (D.leafAddr i) (D.leafTail x) :=
      (D.prependWord_leafAddr_leafTail x).symm
    have hgx : mkTreePair D R τ • x = PiNat.prependWord (R.leafAddr (τ i)) (D.leafTail x) := by
      conv_lhs => rw [hxw, mkTreePair_smul_prependWord]
    have hn0 : (0 : ℝ) < n := by positivity
    have hpow1 : (n : ℝ) ^ (D.leafAddr i).length ≠ 0 := pow_ne_zero _ hn0.ne'
    have hpow2 : (n : ℝ) ^ (R.leafAddr (τ i)).length ≠ 0 := pow_ne_zero _ hn0.ne'
    conv_lhs =>
      rw [show (⟨mkTreePair D R τ, mkTreePair_mem_thompsonTn_iff.mpr hτ⟩ : thompsonTn (Fin n)).val =
          mkTreePair D R τ from rfl,
        hgx, cantorToUnitReal_prependWord hn]
    conv_rhs => rw [hxw, cantorToUnitReal_prependWord hn]
    simp only [adicUpper_def, add_sub_cancel_left]
    field_simp [hpow1, hpow2]

/-- The subgroup of `unitInterval ≃ₜ unitInterval` consisting of all $n$-adic piecewise-linear
homeomorphisms of `[0, 1]`. -/
noncomputable def thompsonFnIntervalSubgroup (n : ℕ) (hn : 2 ≤ n) :
    Subgroup (unitInterval ≃ₜ unitInterval) where
  carrier := {f | IsNAdicPLInterval n f}
  one_mem' := by
    have : NeZero n := ⟨by omega⟩
    exact (mem_range_intervalHomeomorph_iff hn 1).mp ⟨1, map_one _⟩
  mul_mem' {f₁ f₂} hf₁ hf₂ := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨g₁, rfl⟩ := (mem_range_intervalHomeomorph_iff hn f₁).mpr hf₁
    obtain ⟨g₂, rfl⟩ := (mem_range_intervalHomeomorph_iff hn f₂).mpr hf₂
    exact (mem_range_intervalHomeomorph_iff hn _).mp ⟨g₁ * g₂, map_mul _ _ _⟩
  inv_mem' {f} hf := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨g, rfl⟩ := (mem_range_intervalHomeomorph_iff hn f).mpr hf
    exact (mem_range_intervalHomeomorph_iff hn _).mp ⟨g⁻¹, map_inv _ _⟩

@[simp] theorem mem_thompsonFnIntervalSubgroup_iff {n : ℕ} (hn : 2 ≤ n)
    (f : unitInterval ≃ₜ unitInterval) :
    f ∈ thompsonFnIntervalSubgroup n hn ↔ IsNAdicPLInterval n f := by rfl

/-- Canonical group isomorphism identifying `ThompsonGroupVn.thompsonFn (Fin n)` with the
piecewise-linear interval group `ThompsonGroupVn.thompsonFnIntervalSubgroup n hn`. -/
noncomputable def thompsonFnEquivIntervalSubgroup {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    thompsonFn (Fin n) ≃* thompsonFnIntervalSubgroup n hn :=
  (MulEquiv.ofBijective (intervalHomeomorph hn).rangeRestrict
    ⟨fun _ _ h ↦ intervalHomeomorph_injective hn (congrArg Subtype.val h),
      fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).trans
    (MulEquiv.subgroupCongr (by ext f; exact mem_range_intervalHomeomorph_iff hn f))

/-- The subgroup of `UnitAddCircle ≃ₜ UnitAddCircle` consisting of all $n$-adic piecewise-linear
homeomorphisms of `S¹ = ℝ / ℤ`. -/
noncomputable def thompsonTnCircleSubgroup (n : ℕ) (hn : 2 ≤ n) :
    Subgroup (UnitAddCircle ≃ₜ UnitAddCircle) where
  carrier := {f | IsNAdicPLCircle n f}
  one_mem' := by
    have : NeZero n := ⟨by omega⟩
    exact (mem_range_circleHomeomorph_iff hn 1).mp ⟨1, map_one _⟩
  mul_mem' {f₁ f₂} hf₁ hf₂ := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨g₁, rfl⟩ := (mem_range_circleHomeomorph_iff hn f₁).mpr hf₁
    obtain ⟨g₂, rfl⟩ := (mem_range_circleHomeomorph_iff hn f₂).mpr hf₂
    exact (mem_range_circleHomeomorph_iff hn _).mp ⟨g₁ * g₂, map_mul _ _ _⟩
  inv_mem' {f} hf := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨g, rfl⟩ := (mem_range_circleHomeomorph_iff hn f).mpr hf
    exact (mem_range_circleHomeomorph_iff hn _).mp ⟨g⁻¹, map_inv _ _⟩

@[simp] theorem mem_thompsonTnCircleSubgroup_iff {n : ℕ} (hn : 2 ≤ n)
    (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    f ∈ thompsonTnCircleSubgroup n hn ↔ IsNAdicPLCircle n f := by rfl

/-- Canonical group isomorphism identifying `ThompsonGroupVn.thompsonTn (Fin n)` with the
piecewise-linear circle group `ThompsonGroupVn.thompsonTnCircleSubgroup n hn`. -/
noncomputable def thompsonTnEquivCircleSubgroup {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    thompsonTn (Fin n) ≃* thompsonTnCircleSubgroup n hn :=
  (MulEquiv.ofBijective (circleHomeomorph hn).rangeRestrict
    ⟨fun _ _ h ↦ circleHomeomorph_injective hn (congrArg Subtype.val h),
      fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).trans
    (MulEquiv.subgroupCongr (by ext f; exact mem_range_circleHomeomorph_iff hn f))

end Realizations

end ThompsonGroupVn
