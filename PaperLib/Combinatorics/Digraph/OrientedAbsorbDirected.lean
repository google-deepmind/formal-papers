module

public import PaperLib.Combinatorics.Digraph.DirectedSwapGadget
public import PaperLib.Combinatorics.Digraph.RobustOrientedAbsorb

import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switch-Poor Absorbers and Unified Oriented-Path Absorption in Robust Expanders

This module proves the switch-poor oriented-path absorbing theorem and combines it with
`Digraph.exists_orientedPath_absorber_of_many_switches` from
`PaperLib.Combinatorics.Digraph.RobustOrientedAbsorb` into the unconditional (Lean with standard
axioms) oriented-path absorbing theorem:

1. **Case 2 (switch-poor oriented-path absorber)**:
   `Digraph.exists_orientedPath_absorber_of_few_switches` handles orientation patterns
   `dirs : Fin L_I → Bool` with at most `(δ₁ / (4 * L_swap)) * |V|` switches by finding
   `Ω(|V|)` disjoint monochromatic runs of length `L_swap` (reducing all-`false` runs to
   all-`true` runs via `D.reverse`), sampling disjoint directed swap tuples
   (`Digraph.IsDirSwapTuple`), linking their internal KOT connectors
   (`Digraph.kotAbsorber_fixedLen_paths`, `Digraph.glue_fixedLen_dirPaths`), and assembling via
   `Digraph.exists_slotted_absorber`.
2. **Unified master theorem**:
   `Digraph.exists_orientedPath_absorber` automatically branches between Case 1
   (`exists_orientedPath_absorber_of_many_switches`) and Case 2
   (`exists_orientedPath_absorber_of_few_switches`), giving an absorbing subset `S_abs` of size
   `L_I + 1 - t` with prescribed start vertex `v_start` for every orientation pattern `dirs` of
   linear length `δ₁ * |V| ≤ L_I ≤ min (ν ^ 3 / 16) ((1 - 4 * τ) / 4) * |V|`.

## Main declarations

- `Digraph.exists_orientedPath_absorber_of_few_switches`
- `Digraph.exists_orientedPath_absorber`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Switch-Poor Absorber and Unified Oriented-Path Absorbing Theorem -/

section DirectedAndMasterAbsorber

/-- Auxiliary fixed swapper length `L_swap` determined by `(ν, τ, η)`:
`L_swap = 2 * (2 * m * (K_conn + 1) + 1) + K_conn + 1`. -/
private noncomputable def dirSwapLen (ν τ η : ℝ) : ℕ :=
  let ν'' : ℝ := min (ν ^ 2 / 2) ((η - 2 * τ) / 2)
  let K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  let m_abs : ℕ := max 1 (Nat.ceil (1 / (2 * ν'')) + 1)
  2 * (2 * m_abs * (K_conn + 1) + 1) + K_conn + 1

private lemma twelve_le_dirSwapLen (ν τ η : ℝ) (hν0 : 0 < ν) : 12 ≤ dirSwapLen ν τ η := by
  dsimp only [dirSwapLen]
  have h1K : 1 ≤ Nat.ceil (2 / ν ^ 3) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hm : 1 ≤ max 1 (Nat.ceil (1 / (2 * min (ν ^ 2 / 2) ((η - 2 * τ) / 2))) + 1) :=
    le_max_left _ _
  have hmul : 2 ≤ max 1 (Nat.ceil (1 / (2 * min (ν ^ 2 / 2) ((η - 2 * τ) / 2))) + 1) *
      (Nat.ceil (2 / ν ^ 3) + 1) := by
    calc 2 = 1 * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul hm (by omega)
  have hmul2 : 4 ≤ 2 * max 1 (Nat.ceil (1 / (2 * min (ν ^ 2 / 2) ((η - 2 * τ) / 2))) + 1) *
      (Nat.ceil (2 / ν ^ 3) + 1) := by
    rw [Nat.mul_assoc]; omega
  omega

/-- Assembly half of Case 2a: given sampled disjoint directed swap tuples `tups`, their internal
fixed-length directed connectors `Pconn`, gap pairs `(c_gap, d_gap)`, and `t + Q` spaced all-`true`
runs of length `L_swap`, assemble the slotted absorber. -/
private lemma dir_absorber_of_family {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    {L_I t m_abs Q : ℕ} (ht1 : 1 ≤ t) (hm1 : 1 ≤ m_abs) (hQ_pos : 0 < Q)
    (hLI_hi : (L_I : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 16)
    (hLI_tau : 2 * (L_I : ℝ) + 5 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    (hn_nu : 32 / ν ^ 2 ≤ (Fintype.card V : ℝ))
    (dirs : Fin L_I → Bool) (v_start : V)
    (c_gap d_gap : Fin t → V) (hc_inj : Function.Injective c_gap)
    (hd_inj : Function.Injective d_gap)
    (hcd_ne : ∀ i j : Fin t, c_gap i ≠ d_gap j)
    (hcd_av0 : ∀ j : Fin t, c_gap j ∉ ({v_start} : Finset V) ∧ d_gap j ∉ ({v_start} : Finset V))
    (tups : Fin Q → Fin (1 + 4 * (2 * m_abs + 1)) → V)
    (htup_not_B₀ : ∀ (q : Fin Q) (p : Fin (1 + 4 * (2 * m_abs + 1))),
      tups q p ∉ insert v_start (univ.image c_gap ∪ univ.image d_gap))
    (htup_disj_eq : ∀ {q₁ q₂ : Fin Q} {p₁ p₂ : Fin (1 + 4 * (2 * m_abs + 1))},
      tups q₁ p₁ = tups q₂ p₂ → q₁ = q₂ ∧ p₁ = p₂)
    (htup_some : ∀ q : Fin Q, ∃ w : V, ∃ j : Fin t,
      IsDirSwapTuple D (by omega : 1 ≤ 2 * m_abs + 1) w (c_gap j) (d_gap j)
        (insert v_start (univ.image c_gap ∪ univ.image d_gap)) (tups q))
    (htup_hit : ∀ (w : V) (j : Fin t), ∃ S : Finset (Fin Q), t ≤ #S ∧
      ∀ q ∈ S, IsDirSwapTuple D (by omega : 1 ≤ 2 * m_abs + 1) w (c_gap j) (d_gap j)
        (insert v_start (univ.image c_gap ∪ univ.image d_gap)) (tups q))
    (Pconn : Fin (Q * (4 * m_abs + 1)) → Fin (Nat.ceil (2 / ν ^ 3) + 1) → V)
    (hPconn_inj : ∀ s, Function.Injective (Pconn s))
    (hPconn_ends : ∀ (q : Fin Q) (c : Fin (4 * m_abs + 1)),
      let s : Fin (Q * (4 * m_abs + 1)) := ⟨q.val * (4 * m_abs + 1) + c.val, by
        have h1 := Nat.mul_le_mul_right (4 * m_abs + 1) (Nat.succ_le_of_lt q.isLt)
        rw [Nat.succ_mul] at h1; omega⟩
      Pconn s 0 = (if c.val < 2 * m_abs then tups q ⟨1 + (2 * c.val + 1), by omega⟩
        else if c.val = 2 * m_abs then tups q ⟨1 + (4 * m_abs + 1), by omega⟩
        else tups q ⟨1 + 2 * (2 * m_abs + 1) + (2 * (c.val - (2 * m_abs + 1)) + 1), by omega⟩) ∧
      Pconn s (Fin.last _) = (if c.val < 2 * m_abs then tups q ⟨1 + (2 * c.val + 2), by omega⟩
        else if c.val = 2 * m_abs then tups q ⟨1 + 2 * (2 * m_abs + 1), by omega⟩
        else tups q ⟨1 + 2 * (2 * m_abs + 1) + (2 * (c.val - (2 * m_abs + 1)) + 2), by omega⟩))
    (hPconn_adj : ∀ s (r : Fin (Nat.ceil (2 / ν ^ 3))),
      D.Adj (Pconn s r.castSucc) (Pconn s r.succ))
    (hPconn_av : ∀ s, ∀ v ∈ slotInteriorFinset (Pconn s),
      v ∉ (insert v_start (univ.image c_gap ∪ univ.image d_gap)) ∪
        univ.biUnion fun q : Fin Q ↦ univ.image (tups q))
    (hPconn_disj : ∀ s₁ s₂, s₁ ≠ s₂ →
      Disjoint (slotInteriorFinset (Pconn s₁)) (slotInteriorFinset (Pconn s₂)))
    (q_pos : Fin (t + Q) → ℕ)
    (hq_gap : ∀ (m : ℕ) (hm : m + 1 < t + Q),
      q_pos ⟨m, by omega⟩ +
        ((2 * (2 * m_abs * (Nat.ceil (2 / ν ^ 3) + 1) + 1) + Nat.ceil (2 / ν ^ 3) + 1) +
          Nat.ceil (2 / ν ^ 3)) ≤ q_pos ⟨m + 1, hm⟩)
    (hq_lo : ∀ m : Fin (t + Q), Nat.ceil (2 / ν ^ 3) ≤ q_pos m)
    (hq_hi : ∀ m : Fin (t + Q),
      q_pos m + (2 * (2 * m_abs * (Nat.ceil (2 / ν ^ 3) + 1) + 1) + Nat.ceil (2 / ν ^ 3) + 1) +
        Nat.ceil (2 / ν ^ 3) ≤ L_I)
    (hq_dir : ∀ m : Fin (t + Q), ∀ (r : ℕ),
      r < 2 * (2 * m_abs * (Nat.ceil (2 / ν ^ 3) + 1) + 1) + Nat.ceil (2 / ν ^ 3) + 1 →
      ∀ h : q_pos m + r < L_I, dirs ⟨q_pos m + r, h⟩ = true) :
    ∃ (S_abs : Finset V) (v_end : V),
      #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
      ∀ U : Finset V, Disjoint U S_abs → #U = t →
        ∃ f : Fin (L_I + 1) → V,
          Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
          univ.image f = S_abs ∪ U ∧
          ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
            else D.Adj (f i.succ) (f i.castSucc) := by
  classical
  let K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  have h1K : 1 ≤ K_conn := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  let k_abs : ℕ := 2 * m_abs + 1
  have hk1 : 1 ≤ k_abs := by omega
  let r_tup : ℕ := 1 + 4 * k_abs
  let C_per : ℕ := 4 * m_abs + 1
  let L_kot : ℕ := 2 * m_abs * (K_conn + 1) + 1
  let L_swap : ℕ := 2 * L_kot + K_conn + 1
  have hLswap_ge2 : 2 ≤ L_swap := by
    have : 2 ≤ m_abs * (K_conn + 1) := by
      calc 2 = 1 * 2 := by ring
        _ ≤ m_abs * (K_conn + 1) := Nat.mul_le_mul hm1 (by omega)
    dsimp [L_swap, L_kot]; omega
  let B₀ : Finset V := insert v_start (univ.image c_gap ∪ univ.image d_gap)
  let mkConn : Fin Q → Fin C_per → Fin (Q * C_per) := fun q c ↦
    ⟨q.val * C_per + c.val, by
      have h1 := Nat.mul_le_mul_right C_per (Nat.succ_le_of_lt q.isLt)
      rw [Nat.succ_mul] at h1; omega⟩
  have hmkConn_inj : ∀ {q₁ q₂ c₁ c₂}, mkConn q₁ c₁ = mkConn q₂ c₂ → q₁ = q₂ ∧ c₁ = c₂ := by
    intro q₁ q₂ c₁ c₂ h
    have hv := congrArg Fin.val h; dsimp [mkConn] at hv
    have hq : q₁.val = q₂.val := by
      have h1 := congrArg (· / C_per) hv
      rw [mul_comm q₁.val C_per, mul_comm q₂.val C_per,
        Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt c₁.isLt, Nat.div_eq_of_lt c₂.isLt, add_zero, add_zero] at h1
      exact h1
    rw [hq] at hv
    exact ⟨Fin.ext hq, Fin.ext (by omega)⟩
  let gwOf : Fin Q → Fin (2 * k_abs) → V := fun q a ↦ tups q ⟨1 + a.val, by omega⟩
  let gyOf : Fin Q → Fin (2 * k_abs) → V := fun q a ↦ tups q ⟨1 + 2 * k_abs + a.val, by omega⟩
  let yOf : Fin Q → V := fun q ↦ tups q ⟨0, by omega⟩
  let QwOf : Fin Q → Fin (2 * m_abs) → Fin (K_conn + 1) → V := fun q j ↦
    Pconn (mkConn q ⟨j.val, by omega⟩)
  let PmidOf : Fin Q → Fin (K_conn + 1) → V := fun q ↦ Pconn (mkConn q ⟨2 * m_abs, by omega⟩)
  let QyOf : Fin Q → Fin (2 * m_abs) → Fin (K_conn + 1) → V := fun q j ↦
    Pconn (mkConn q ⟨2 * m_abs + 1 + j.val, by omega⟩)
  have hnot_tup : ∀ (s : Fin (Q * C_per)) (q : Fin Q) (p : Fin r_tup),
      tups q p ∉ slotInteriorFinset (Pconn s) := fun s q p hv ↦
    hPconn_av s _ hv (mem_union_right _ (mem_biUnion.mpr
      ⟨q, mem_univ _, mem_image_of_mem _ (mem_univ _)⟩))
  have hAw_exists : ∀ q : Fin Q,
      ∃ P_out : List V,
        P_out.Nodup ∧ P_out.IsChain D.Adj ∧ P_out.length = L_kot + 1 ∧
        P_out.head? = some (gwOf q ⟨0, by omega⟩) ∧
        P_out.getLast? = some (gwOf q ⟨4 * m_abs + 1, by omega⟩) ∧
        P_out.toFinset = univ.image (gwOf q) ∪
          (univ.biUnion fun j : Fin (2 * m_abs) ↦ slotInteriorFinset (QwOf q j)) ∧
        ∀ x : V, IsAbsGadget D hk1 x (gwOf q) → x ∉ P_out.toFinset →
          ∃ P_in : List V,
            P_in.Nodup ∧ P_in.IsChain D.Adj ∧ P_in.length = L_kot + 2 ∧
            P_in.head? = some (gwOf q ⟨0, by omega⟩) ∧
            P_in.getLast? = some (gwOf q ⟨4 * m_abs + 1, by omega⟩) ∧
            P_in.toFinset = insert x P_out.toFinset := fun q ↦ by
    obtain ⟨_, _, hι⟩ := htup_some q
    rw [isDirSwapTuple_def] at hι
    have hg := (isAbsGadget_iff _ _ _ _).mp hι.2.2.2.2.1
    exact kotAbsorber_fixedLen_paths D hm1 h1K (gwOf q) hg.1 hg.2.2.1 (QwOf q)
      (fun j ↦ hPconn_inj _)
      (fun j ↦ by
        have h := hPconn_ends q ⟨j.val, by omega⟩
        simpa [QwOf, mkConn, j.isLt, gwOf] using h)
      (fun j r ↦ hPconn_adj _ r)
      (fun j₁ j₂ hne ↦ hPconn_disj _ _ fun h ↦ hne (Fin.ext (by
        have := congrArg Fin.val (hmkConn_inj h).2; dsimp at this; exact this)))
      (fun j v hv hm ↦ by obtain ⟨a, _, rfl⟩ := mem_image.mp hm; exact hnot_tup _ q _ hv)
  choose Pw_out hPw_nod hPw_ch hPw_len hPw_hd hPw_lt hPw_set hPw_in using hAw_exists
  have hAy_exists : ∀ q : Fin Q,
      ∃ P_out : List V,
        P_out.Nodup ∧ P_out.IsChain D.Adj ∧ P_out.length = L_kot + 1 ∧
        P_out.head? = some (gyOf q ⟨0, by omega⟩) ∧
        P_out.getLast? = some (gyOf q ⟨4 * m_abs + 1, by omega⟩) ∧
        P_out.toFinset = univ.image (gyOf q) ∪
          (univ.biUnion fun j : Fin (2 * m_abs) ↦ slotInteriorFinset (QyOf q j)) ∧
        ∃ P_in : List V,
          P_in.Nodup ∧ P_in.IsChain D.Adj ∧ P_in.length = L_kot + 2 ∧
          P_in.head? = some (gyOf q ⟨0, by omega⟩) ∧
          P_in.getLast? = some (gyOf q ⟨4 * m_abs + 1, by omega⟩) ∧
          P_in.toFinset = insert (yOf q) P_out.toFinset := fun q ↦ by
    obtain ⟨_, _, hι⟩ := htup_some q
    rw [isDirSwapTuple_def] at hι
    have hg := hι.2.2.2.2.2
    have hg' := (isAbsGadget_iff _ _ _ _).mp hg
    obtain ⟨P_out, h1, h2, h3, h4, h5, h6, h7⟩ :=
      kotAbsorber_fixedLen_paths D hm1 h1K (gyOf q) hg'.1 hg'.2.2.1 (QyOf q)
        (fun j ↦ hPconn_inj _)
        (fun j ↦ by
          have h := hPconn_ends q ⟨2 * m_abs + 1 + j.val, by omega⟩
          simpa [QyOf, mkConn, show ¬ (2 * m_abs + 1 + j.val < 2 * m_abs) by omega,
            show 2 * m_abs + 1 + j.val ≠ 2 * m_abs by omega, gyOf] using h)
        (fun j r ↦ hPconn_adj _ r)
        (fun j₁ j₂ hne ↦ hPconn_disj _ _ fun h ↦ hne (Fin.ext (by
          have := congrArg Fin.val (hmkConn_inj h).2; dsimp at this; omega)))
        (fun j v hv hm ↦ by obtain ⟨a, _, rfl⟩ := mem_image.mp hm; exact hnot_tup _ q _ hv)
    have hy_not : yOf q ∉ P_out.toFinset := by
      rw [h6]; intro hm; rcases mem_union.mp hm with hm1 | hm2
      · obtain ⟨a, _, hEq⟩ := mem_image.mp hm1
        have := congrArg Fin.val (htup_disj_eq hEq).2; dsimp at this; omega
      · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm2; exact hnot_tup _ q _ hj
    exact ⟨P_out, h1, h2, h3, h4, h5, h6, h7 (yOf q) hg hy_not⟩
  choose Py_out hPy_nod hPy_ch hPy_len hPy_hd hPy_lt hPy_set Py_in hPyi_nod hPyi_ch hPyi_len
    hPyi_hd hPyi_lt hPyi_set using hAy_exists
  have hPwy_disj : ∀ q : Fin Q, Disjoint (Pw_out q).toFinset (Py_in q).toFinset := fun q ↦ by
    rw [hPw_set q, hPyi_set q, hPy_set q, disjoint_left]
    intro v hv1 hv2
    rcases mem_union.mp hv1 with hwG | hwC
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hwG
      rcases mem_insert.mp hv2 with hy | hv2'
      · have := congrArg Fin.val (htup_disj_eq hy).2; dsimp at this; omega
      · rcases mem_union.mp hv2' with hyG | hyC
        · obtain ⟨b, _, hEq⟩ := mem_image.mp hyG
          have := congrArg Fin.val (htup_disj_eq hEq).2; dsimp at this; omega
        · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hyC; exact hnot_tup _ q _ hj
    · obtain ⟨j₁, _, hj1⟩ := mem_biUnion.mp hwC
      rcases mem_insert.mp hv2 with rfl | hv2'
      · exact hnot_tup _ q _ hj1
      · rcases mem_union.mp hv2' with hyG | hyC
        · obtain ⟨b, _, rfl⟩ := mem_image.mp hyG; exact hnot_tup _ q _ hj1
        · obtain ⟨j₂, _, hj2⟩ := mem_biUnion.mp hyC
          exact disjoint_left.mp (hPconn_disj _ _ fun h ↦ by
            have := congrArg Fin.val (hmkConn_inj h).2; dsimp at this; omega) hj1 hj2
  have hPmid_av_w : ∀ q : Fin Q, Disjoint (slotInteriorFinset (PmidOf q)) (Pw_out q).toFinset :=
    fun q ↦ by
      rw [hPw_set q, disjoint_left]; intro v hvm hvw
      rcases mem_union.mp hvw with hwG | hwC
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hwG; exact hnot_tup _ q _ hvm
      · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hwC
        exact disjoint_left.mp (hPconn_disj _ _ fun h ↦ by
          have := congrArg Fin.val (hmkConn_inj h).2; dsimp at this; omega) hvm hj
  have hPmid_av_yi : ∀ q : Fin Q, Disjoint (slotInteriorFinset (PmidOf q)) (Py_in q).toFinset :=
    fun q ↦ by
      rw [hPyi_set q, hPy_set q, disjoint_left]; intro v hvm hvy
      rcases mem_insert.mp hvy with rfl | hvy'
      · exact hnot_tup _ q _ hvm
      · rcases mem_union.mp hvy' with hyG | hyC
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hyG; exact hnot_tup _ q _ hvm
        · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hyC
          exact disjoint_left.mp (hPconn_disj _ _ fun h ↦ by
            have := congrArg Fin.val (hmkConn_inj h).2; dsimp at this; omega) hvm hj
  have hPmid_ends : ∀ q : Fin Q,
      PmidOf q 0 = gwOf q ⟨4 * m_abs + 1, by omega⟩ ∧
      PmidOf q (Fin.last K_conn) = gyOf q ⟨0, by omega⟩ := fun q ↦ by
    have h := hPconn_ends q ⟨2 * m_abs, by omega⟩
    simpa [PmidOf, mkConn, gwOf, gyOf] using h
  have hBase_exists : ∀ q : Fin Q,
      ∃ f : Fin (L_swap + 1) → V,
        Function.Injective f ∧ f 0 = gwOf q ⟨0, by omega⟩ ∧
        f (Fin.last L_swap) = gyOf q ⟨4 * m_abs + 1, by omega⟩ ∧
        (∀ r : Fin L_swap, D.Adj (f r.castSucc) (f r.succ)) ∧
        slotInteriorFinset f =
          (((Pw_out q).toFinset ∪ slotInteriorFinset (PmidOf q) ∪ (Py_in q).toFinset).erase
            (gwOf q ⟨0, by omega⟩)).erase (gyOf q ⟨4 * m_abs + 1, by omega⟩) := fun q ↦
    glue_fixedLen_dirPaths h1K (hPw_nod q) (hPw_ch q) (hPw_hd q) (hPw_lt q)
      (hPyi_nod q) (hPyi_ch q) (hPyi_hd q) (hPyi_lt q) (hPwy_disj q)
      (PmidOf q) (hPconn_inj _) (hPmid_ends q).1 (hPmid_ends q).2
      (fun r ↦ hPconn_adj _ r) (hPmid_av_w q) (hPmid_av_yi q)
      (by rw [hPw_len q, hPyi_len q]; dsimp [L_swap]; omega)
  choose baseF hbaseF_inj hbaseF_0 hbaseF_last hbaseF_adj hbaseF_int using hBase_exists
  let a : Fin (t + Q) → ℕ := q_pos
  let b : Fin (t + Q) → ℕ := fun m ↦ if m.val < t then q_pos m + 2 else q_pos m + L_swap
  have hLayout : IsSlotLayout K_conn L_I (t + Q) a b :=
    { one_le_K := h1K
      one_le_N := by omega
      first_margin := hq_lo ⟨0, by omega⟩
      two_le_slot := fun m ↦ by dsimp only [a, b]; split_ifs <;> omega
      gap_margin := fun m hm ↦ by
        have := hq_gap m hm; dsimp only [a, b, L_swap, L_kot, K_conn] at this ⊢
        split_ifs <;> omega
      last_margin := by
        have := hq_hi ⟨t + Q - 1, by omega⟩
        dsimp only [b, L_swap, L_kot, K_conn] at this ⊢; split_ifs <;> omega }
  let leftV : Fin (t + Q) → V := fun m ↦
    if hm : m.val < t then c_gap ⟨m.val, hm⟩
    else gwOf ⟨m.val - t, by omega⟩ ⟨0, by omega⟩
  let rightV : Fin (t + Q) → V := fun m ↦
    if hm : m.val < t then d_gap ⟨m.val, hm⟩
    else gyOf ⟨m.val - t, by omega⟩ ⟨4 * m_abs + 1, by omega⟩
  have hlv_inj : Function.Injective leftV := fun m₁ m₂ hEq ↦ by
    dsimp only [leftV] at hEq; split_ifs at hEq with hm1 hm2 hm2'
    · exact Fin.ext (by simpa using congrArg Fin.val (hc_inj hEq))
    · exfalso; exact htup_not_B₀ _ _ (hEq ▸ mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
    · exfalso; exact htup_not_B₀ _ _ (hEq.symm ▸ mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
    · have hq := congrArg Fin.val (htup_disj_eq hEq).1; dsimp at hq; exact Fin.ext (by omega)
  have hrv_inj : Function.Injective rightV := fun m₁ m₂ hEq ↦ by
    dsimp only [rightV] at hEq; split_ifs at hEq with hm1 hm2 hm2'
    · exact Fin.ext (by simpa using congrArg Fin.val (hd_inj hEq))
    · exfalso; exact htup_not_B₀ _ _ (hEq ▸ mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
    · exfalso; exact htup_not_B₀ _ _ (hEq.symm ▸ mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
    · have hq := congrArg Fin.val (htup_disj_eq hEq).1; dsimp at hq; exact Fin.ext (by omega)
  have hlrv_ne : ∀ m₁ m₂ : Fin (t + Q), leftV m₁ ≠ rightV m₂ := fun m₁ m₂ hEq ↦ by
    dsimp only [leftV, rightV] at hEq; split_ifs at hEq with hm1 hm2 hm2'
    · exact hcd_ne _ _ hEq
    · exact htup_not_B₀ _ _ (hEq ▸ mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
    · exact htup_not_B₀ _ _ (hEq.symm ▸ mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
    · have hp := congrArg Fin.val (htup_disj_eq hEq).2
      dsimp only [gwOf, gyOf, k_abs] at hp; omega
  have hstart_av : ∀ m : Fin (t + Q), leftV m ≠ v_start ∧ rightV m ≠ v_start := fun m ↦ by
    constructor <;> dsimp only [leftV, rightV] <;> split_ifs with hm
    · exact fun h ↦ (hcd_av0 ⟨m.val, hm⟩).1 (mem_singleton.mpr h)
    · exact fun h ↦ htup_not_B₀ _ _ (by
        dsimp only [gwOf] at h; rw [h]; exact mem_insert_self v_start _)
    · exact fun h ↦ (hcd_av0 ⟨m.val, hm⟩).2 (mem_singleton.mpr h)
    · exact fun h ↦ htup_not_B₀ _ _ (by
        dsimp only [gyOf] at h; rw [h]; exact mem_insert_self v_start _)
  have hslot_len_eq : ∀ q : Fin Q, b ⟨t + q.val, by omega⟩ - a ⟨t + q.val, by omega⟩ = L_swap :=
    fun q ↦ by simp [a, b, show ¬ (t + q.val < t) by omega]
  let baseSlot : ∀ q : Fin Q, Fin (b ⟨t + q.val, by omega⟩ - a ⟨t + q.val, by omega⟩ + 1) → V :=
    fun q r ↦ baseF q ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (congrArg (· + 1) (hslot_len_eq q))⟩
  have hbaseSlot_int : ∀ q : Fin Q,
      slotInteriorFinset (baseSlot q) = slotInteriorFinset (baseF q) :=
    fun q ↦ by
      ext v; simp only [mem_slotInteriorFinset_iff, baseSlot]
      exact ⟨fun ⟨r, ⟨hr0, hrb⟩, hv⟩ ↦
          ⟨⟨r.val, Nat.lt_of_lt_of_eq r.isLt (congrArg (· + 1) (hslot_len_eq q))⟩,
            ⟨hr0, Nat.lt_of_lt_of_eq hrb (hslot_len_eq q)⟩, hv⟩,
        fun ⟨r, ⟨hr0, hrL⟩, hv⟩ ↦
          ⟨⟨r.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_eq hrL (hslot_len_eq q).symm)⟩,
            ⟨hr0, Nat.lt_of_lt_of_eq hrL (hslot_len_eq q).symm⟩, hv⟩⟩
  have hbase_mem_char : ∀ (q : Fin Q) (v : V), v ∈ slotInteriorFinset (baseF q) →
      (∃ p : Fin r_tup, p.val ≠ 1 ∧ p.val ≠ 4 * k_abs ∧ tups q p = v) ∨
      (∃ c : Fin C_per, v ∈ slotInteriorFinset (Pconn (mkConn q c))) := by
    intro q v hv
    rw [hbaseF_int q, mem_erase, mem_erase] at hv
    rcases hv with ⟨hvy_end, hvw_st, hvU⟩
    rcases mem_union.mp hvU with hvWM | hvYi
    · rcases mem_union.mp hvWM with hvW | hvM
      · rw [hPw_set q] at hvW
        rcases mem_union.mp hvW with hwG | hwC
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hwG
          refine Or.inl ⟨⟨1 + a.val, by omega⟩, ?_, by dsimp; omega, rfl⟩
          intro ha0; apply hvw_st
          exact congrArg (gwOf q) (Fin.ext (by dsimp at ha0 ⊢; omega))
        · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hwC
          exact Or.inr ⟨⟨j.val, by omega⟩, hj⟩
      · exact Or.inr ⟨⟨2 * m_abs, by omega⟩, hvM⟩
    · rw [hPyi_set q, hPy_set q] at hvYi
      rcases mem_insert.mp hvYi with rfl | hvY
      · exact Or.inl ⟨⟨0, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
      · rcases mem_union.mp hvY with hyG | hyC
        · obtain ⟨a, _, rfl⟩ := mem_image.mp hyG
          refine Or.inl ⟨⟨1 + 2 * k_abs + a.val, by omega⟩, by dsimp; omega, ?_, rfl⟩
          intro haL; apply hvy_end
          exact congrArg (gyOf q) (Fin.ext (by dsimp [k_abs] at haL ⊢; omega))
        · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hyC
          exact Or.inr ⟨⟨2 * m_abs + 1 + j.val, by omega⟩, hj⟩
  have hbase_inj : ∀ q : Fin Q, Function.Injective (baseSlot q) := fun q r₁ r₂ hEq ↦
    Fin.ext (by simpa using congrArg Fin.val (hbaseF_inj q hEq))
  have hbase_av : ∀ q : Fin Q, ∀ v ∈ slotInteriorFinset (baseSlot q),
      v ≠ v_start ∧ ∀ m : Fin (t + Q), v ≠ leftV m ∧ v ≠ rightV m := fun q v hv ↦ by
    rw [hbaseSlot_int q] at hv
    rcases hbase_mem_char q v hv with ⟨p, hp1, hpL, rfl⟩ | ⟨c, hvc⟩
    · refine ⟨fun h ↦ htup_not_B₀ q p (by rw [h]; exact mem_insert_self v_start _),
        fun m ↦ ⟨?_, ?_⟩⟩
      · dsimp only [leftV]; split_ifs with hm
        · exact fun h ↦ htup_not_B₀ q p (h ▸ mem_insert_of_mem
            (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
        · intro h; exact hp1 (by
            have := congrArg Fin.val (htup_disj_eq h).2; dsimp at this; exact this)
      · dsimp only [rightV]; split_ifs with hm
        · exact fun h ↦ htup_not_B₀ q p (h ▸ mem_insert_of_mem
            (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
        · intro h; exact hpL (by
            have := congrArg Fin.val (htup_disj_eq h).2; dsimp [k_abs] at this ⊢; omega)
    · have hnotRes := hPconn_av (mkConn q c) v hvc
      refine ⟨fun h ↦ hnotRes (mem_union_left _ (by rw [h]; exact mem_insert_self v_start _)),
        fun m ↦ ⟨?_, ?_⟩⟩
      · dsimp only [leftV]; split_ifs with hm
        · exact fun h ↦ hnotRes (mem_union_left _ (h ▸ mem_insert_of_mem
            (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _)))))
        · exact fun h ↦ hnotRes (mem_union_right _ (mem_biUnion.mpr
            ⟨_, mem_univ _, by
              dsimp only [gwOf] at h; rw [h]; exact mem_image_of_mem (tups _) (mem_univ _)⟩))
      · dsimp only [rightV]; split_ifs with hm
        · exact fun h ↦ hnotRes (mem_union_left _ (h ▸ mem_insert_of_mem
            (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _)))))
        · exact fun h ↦ hnotRes (mem_union_right _ (mem_biUnion.mpr
            ⟨_, mem_univ _, by
              dsimp only [gyOf] at h; rw [h]; exact mem_image_of_mem (tups _) (mem_univ _)⟩))
  have hbase_disj : ∀ q₁ q₂ : Fin Q, q₁ ≠ q₂ →
      Disjoint (slotInteriorFinset (baseSlot q₁)) (slotInteriorFinset (baseSlot q₂)) := by
    intro q₁ q₂ hne
    rw [hbaseSlot_int q₁, hbaseSlot_int q₂, disjoint_left]
    intro v hv1 hv2
    rcases hbase_mem_char q₁ v hv1 with ⟨p₁, _, _, hv1_eq⟩ | ⟨c₁, hvc1⟩ <;>
      rcases hbase_mem_char q₂ v hv2 with ⟨p₂, _, _, hv2_eq⟩ | ⟨c₂, hvc2⟩
    · exact hne (htup_disj_eq (hv1_eq.trans hv2_eq.symm)).1
    · exact hnot_tup _ q₁ p₁ (hv1_eq ▸ hvc2)
    · exact hnot_tup _ q₂ p₂ (hv2_eq ▸ hvc1)
    · exact disjoint_left.mp (hPconn_disj _ _ fun h ↦ hne (hmkConn_inj h).1) hvc1 hvc2
  refine exists_slotted_absorber hD hdeg hν0 hν4 hντ hτη hντη h4τ ht1 hLI_hi hLI_tau
    hn_nu dirs v_start hLayout (fun j ↦ by simp [a, b, j.isLt])
    leftV rightV hlv_inj hrv_inj hlrv_ne hstart_av
    baseSlot hbase_inj hbase_av hbase_disj ?_
  intro U hU_disj hU_card
  let u_enum : Fin t ≃ U :=
    (finCongr hU_card.symm).trans
      ((finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm)
  let avail : Fin t → Finset (Fin Q) := fun j ↦
    univ.filter fun q : Fin Q ↦ IsDirSwapTuple D hk1 (u_enum j).val (c_gap j) (d_gap j) B₀ (tups q)
  have havail_lb : ∀ j ∈ (univ : Finset (Fin t)), #(univ : Finset (Fin t)) ≤ #(avail j) := by
    intro j _
    rw [card_univ, Fintype.card_fin]
    obtain ⟨S, hSt, hSok⟩ := htup_hit (u_enum j).val j
    exact hSt.trans (card_le_card fun q hq ↦ mem_filter.mpr ⟨mem_univ _, hSok q hq⟩)
  obtain ⟨φ, hφ_mem, hφ_injOn⟩ := exists_greedy_inj_assign ⟨0, hQ_pos⟩ univ avail havail_lb
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ hφ_injOn (mem_univ _) (mem_univ _) h
  have hφ_ok : ∀ j : Fin t, IsDirSwapTuple D hk1 (u_enum j).val (c_gap j) (d_gap j) B₀
      (tups (φ j)) := fun j ↦ (mem_filter.mp (hφ_mem j (mem_univ j))).2
  have hSwap_exists : ∀ j : Fin t,
      ∃ f : Fin (L_swap + 1) → V,
        Function.Injective f ∧ f 0 = gwOf (φ j) ⟨0, by omega⟩ ∧
        f (Fin.last L_swap) = gyOf (φ j) ⟨4 * m_abs + 1, by omega⟩ ∧
        (∀ r : Fin L_swap, D.Adj (f r.castSucc) (f r.succ)) ∧
        slotInteriorFinset f =
          insert (u_enum j).val ((slotInteriorFinset (baseF (φ j))).erase (yOf (φ j))) := by
    intro j
    let q := φ j; let u := (u_enum j).val
    have hu_not_base : u ∉ (Pw_out q).toFinset ∧ u ∉ slotInteriorFinset (PmidOf q) ∧
        u ∉ (Py_out q).toFinset ∧ u ≠ gwOf q ⟨0, by omega⟩ ∧
        u ≠ gyOf q ⟨4 * m_abs + 1, by omega⟩ := by
      have hu_not_res : u ∉ insert v_start ((univ.image leftV ∪ univ.image rightV) ∪
          univ.biUnion fun i : Fin Q ↦ slotInteriorFinset (baseSlot i)) :=
        disjoint_left.mp hU_disj (u_enum j).property
      have hneL : u ≠ gwOf q ⟨0, by omega⟩ := fun h ↦ hu_not_res (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨t + q.val, by omega⟩, mem_univ _,
          by simp [leftV, show ¬ (t + q.val < t) by omega, h]⟩))))
      have hneR : u ≠ gyOf q ⟨4 * m_abs + 1, by omega⟩ := fun h ↦ hu_not_res (mem_insert_of_mem
        (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨⟨t + q.val, by omega⟩, mem_univ _,
          by simp [rightV, show ¬ (t + q.val < t) by omega, h]⟩))))
      have hnotInt : u ∉ slotInteriorFinset (baseF q) := fun h ↦ hu_not_res (mem_insert_of_mem
        (mem_union_right _ (mem_biUnion.mpr ⟨q, mem_univ _, (hbaseSlot_int q).symm ▸ h⟩)))
      rw [hbaseF_int q, mem_erase, mem_erase] at hnotInt
      refine ⟨fun h ↦ hnotInt ⟨hneR, hneL, mem_union_left _ (mem_union_left _ h)⟩,
        fun h ↦ hnotInt ⟨hneR, hneL, mem_union_left _ (mem_union_right _ h)⟩,
        fun h ↦ hnotInt ⟨hneR, hneL, mem_union_right _
          (by rw [hPyi_set q]; exact mem_insert_of_mem h)⟩,
        hneL, hneR⟩
    obtain ⟨Pwi, hPwi_nod, hPwi_ch, hPwi_len, hPwi_hd, hPwi_lt, hPwi_set⟩ :=
      hPw_in q u (by have hφj := hφ_ok j; rw [isDirSwapTuple_def] at hφj; exact hφj.2.2.2.2.1)
        hu_not_base.1
    have hdisj12 : Disjoint Pwi.toFinset (Py_out q).toFinset := by
      rw [hPwi_set, disjoint_insert_left]
      exact ⟨hu_not_base.2.2.1,
        (hPwy_disj q).mono_right (by rw [hPyi_set q]; exact subset_insert _ _)⟩
    have hdisjM1 : Disjoint (slotInteriorFinset (PmidOf q)) Pwi.toFinset := by
      rw [hPwi_set, disjoint_insert_right]; exact ⟨hu_not_base.2.1, hPmid_av_w q⟩
    have hdisjM2 : Disjoint (slotInteriorFinset (PmidOf q)) (Py_out q).toFinset :=
      (hPmid_av_yi q).mono_right (by rw [hPyi_set q]; exact subset_insert _ _)
    obtain ⟨f, hfinj, hf0, hfL, hfadj, hfint⟩ :=
      glue_fixedLen_dirPaths (L := L_swap) h1K hPwi_nod hPwi_ch hPwi_hd hPwi_lt
        (hPy_nod q) (hPy_ch q) (hPy_hd q) (hPy_lt q) hdisj12
        (PmidOf q) (hPconn_inj _) (hPmid_ends q).1 (hPmid_ends q).2
        (fun r ↦ hPconn_adj _ r) hdisjM1 hdisjM2
        (by rw [hPwi_len, hPy_len q]; dsimp only [L_swap]; omega)
    refine ⟨f, hfinj, hf0, hfL, hfadj, ?_⟩
    rw [hfint, hPwi_set, hbaseF_int q, hPyi_set q]
    have hy_not_w : yOf q ∉ (Pw_out q).toFinset := fun h ↦
      disjoint_left.mp (hPwy_disj q) h (by rw [hPyi_set q]; exact mem_insert_self _ _)
    have hy_not_m : yOf q ∉ slotInteriorFinset (PmidOf q) := fun h ↦
      disjoint_left.mp (hPmid_av_yi q) h (by rw [hPyi_set q]; exact mem_insert_self _ _)
    have hy_not_yo : yOf q ∉ (Py_out q).toFinset := by
      rw [hPy_set q]; intro hm; rcases mem_union.mp hm with hm1 | hm2
      · obtain ⟨a, _, hEq⟩ := mem_image.mp hm1
        have := congrArg Fin.val (htup_disj_eq hEq).2; dsimp at this; omega
      · obtain ⟨j', _, hj'⟩ := mem_biUnion.mp hm2; exact hnot_tup _ q _ hj'
    ext v; simp only [mem_erase, mem_union, mem_insert]
    constructor
    · rintro ⟨hvR, hvL, ((hvu | hvw) | hvm) | hvyo⟩
      · exact Or.inl hvu
      · exact Or.inr ⟨fun h ↦ hy_not_w (h ▸ hvw), hvR, hvL, Or.inl (Or.inl hvw)⟩
      · exact Or.inr ⟨fun h ↦ hy_not_m (h ▸ hvm), hvR, hvL, Or.inl (Or.inr hvm)⟩
      · exact Or.inr ⟨fun h ↦ hy_not_yo (h ▸ hvyo), hvR, hvL, Or.inr (Or.inr hvyo)⟩
    · rintro (rfl | ⟨hvy, hvR, hvL, (hvw | hvm) | (rfl | hvyo)⟩)
      · exact ⟨hu_not_base.2.2.2.2, hu_not_base.2.2.2.1, Or.inl (Or.inl (Or.inl rfl))⟩
      · exact ⟨hvR, hvL, Or.inl (Or.inl (Or.inr hvw))⟩
      · exact ⟨hvR, hvL, Or.inl (Or.inr hvm)⟩
      · exact (hvy rfl).elim
      · exact ⟨hvR, hvL, Or.inr hvyo⟩
  choose swapF hswapF_inj hswapF_0 hswapF_last hswapF_adj hswapF_int using hSwap_exists
  let gapMid : Fin t → V := fun j ↦ yOf (φ j)
  let absSlot : ∀ q : Fin Q, Fin (b ⟨t + q.val, by omega⟩ - a ⟨t + q.val, by omega⟩ + 1) → V :=
    fun q r ↦
      if hj : ∃ j : Fin t, φ j = q then
        swapF hj.choose ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (congrArg (· + 1) (hslot_len_eq q))⟩
      else baseSlot q r
  have habsSlot_int : ∀ q : Fin Q,
      slotInteriorFinset (absSlot q) =
        if hj : ∃ j : Fin t, φ j = q then slotInteriorFinset (swapF hj.choose)
        else slotInteriorFinset (baseSlot q) := fun q ↦ by
    by_cases hj : ∃ j : Fin t, φ j = q
    · simp only [hj, ↓reduceDIte]
      ext v; simp only [mem_slotInteriorFinset_iff, absSlot, hj, ↓reduceDIte]
      exact ⟨fun ⟨r, ⟨hr0, hrb⟩, hv⟩ ↦
          ⟨⟨r.val, Nat.lt_of_lt_of_eq r.isLt (congrArg (· + 1) (hslot_len_eq q))⟩,
            ⟨hr0, Nat.lt_of_lt_of_eq hrb (hslot_len_eq q)⟩, hv⟩,
        fun ⟨r, ⟨hr0, hrL⟩, hv⟩ ↦
          ⟨⟨r.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_eq hrL (hslot_len_eq q).symm)⟩,
            ⟨hr0, Nat.lt_of_lt_of_eq hrL (hslot_len_eq q).symm⟩, hv⟩⟩
    · simp only [hj, ↓reduceDIte]; ext v; simp [mem_slotInteriorFinset_iff, absSlot, hj]
  refine ⟨gapMid, absSlot, ?_, ?_, ?_⟩
  · intro j
    have hlt0 : a ⟨j.val, by omega⟩ < L_I := by
      have := hq_hi ⟨j.val, by omega⟩; dsimp [a, L_swap, L_kot, K_conn] at this ⊢; omega
    have hlt1 : a ⟨j.val, by omega⟩ + 1 < L_I := by
      have := hq_hi ⟨j.val, by omega⟩; dsimp [a, L_swap, L_kot, K_conn] at this ⊢; omega
    have hd0 : dirs ⟨a ⟨j.val, by omega⟩, hlt0⟩ = true :=
      hq_dir ⟨j.val, by omega⟩ 0 (by omega) hlt0
    have hd1 : dirs ⟨a ⟨j.val, by omega⟩ + 1, hlt1⟩ = true :=
      hq_dir ⟨j.val, by omega⟩ 1 (by omega) hlt1
    simp only [hd0, hd1, ↓reduceIte, leftV, rightV, j.isLt, ↓reduceDIte, gapMid, yOf]
    have hφj := hφ_ok j
    rw [isDirSwapTuple_def] at hφj
    exact ⟨hφj.2.2.1, hφj.2.2.2.1⟩
  · intro q
    have hlv : leftV ⟨t + q.val, by omega⟩ = gwOf q ⟨0, by omega⟩ := by
      simp [leftV, show ¬ (t + q.val < t) by omega]
    have hrv : rightV ⟨t + q.val, by omega⟩ = gyOf q ⟨4 * m_abs + 1, by omega⟩ := by
      simp [rightV, show ¬ (t + q.val < t) by omega]
    refine ⟨?_, ?_, fun r ↦ ?_⟩
    · dsimp only [absSlot]; split_ifs with hj
      · rw [hlv]
        exact (congrArg (swapF hj.choose) (Fin.ext rfl)).trans
          ((hswapF_0 hj.choose).trans (congrArg (fun x ↦ gwOf x ⟨0, by omega⟩) hj.choose_spec))
      · rw [hlv]; exact hbaseF_0 q
    · dsimp only [absSlot]; split_ifs with hj
      · rw [hrv]
        exact (congrArg (swapF hj.choose) (Fin.ext (by simp [hslot_len_eq q]))).trans
          ((hswapF_last hj.choose).trans
            (congrArg (fun x ↦ gyOf x ⟨4 * m_abs + 1, by omega⟩) hj.choose_spec))
      · rw [hrv, ← hbaseF_last q]
        exact congrArg (baseF q) (Fin.ext (by simp [hslot_len_eq q]))
    · have hr_lt : r.val < L_swap := Nat.lt_of_lt_of_eq r.isLt (hslot_len_eq q)
      have hlt_r : a ⟨t + q.val, by omega⟩ + r.val < L_I := by
        have := hq_hi ⟨t + q.val, by omega⟩
        dsimp [a, L_swap, L_kot, K_conn] at this hr_lt ⊢; omega
      have hd : dirs ⟨a ⟨t + q.val, by omega⟩ + r.val, hlt_r⟩ = true :=
        hq_dir ⟨t + q.val, by omega⟩ r.val
          (by dsimp only [L_swap, L_kot, K_conn] at hr_lt; exact hr_lt) hlt_r
      simp only [hd, ↓reduceIte]
      dsimp only [absSlot]; split_ifs with hj
      · exact hswapF_adj hj.choose ⟨r.val, hr_lt⟩
      · exact hbaseF_adj q ⟨r.val, hr_lt⟩
  · have hy_mem_base : ∀ j : Fin t, yOf (φ j) ∈ slotInteriorFinset (baseF (φ j)) := fun j ↦ by
      rw [hbaseF_int (φ j), hPyi_set (φ j), mem_erase, mem_erase]
      refine ⟨fun h ↦ by have hp := congrArg Fin.val (htup_disj_eq h).2; simp at hp,
        fun h ↦ by have hp := congrArg Fin.val (htup_disj_eq h).2; simp at hp,
        mem_union_right _ (mem_insert_self _ _)⟩
    ext v
    simp only [mem_union, mem_image, mem_univ, true_and, mem_biUnion]
    simp_rw [habsSlot_int, hbaseSlot_int]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨q, hq⟩)
      · exact Or.inl ⟨φ j, hy_mem_base j⟩
      · split_ifs at hq with hj
        · rw [hswapF_int hj.choose, mem_insert, mem_erase] at hq
          rcases hq with rfl | ⟨_, hvB⟩
          · exact Or.inr (u_enum hj.choose).property
          · exact Or.inl ⟨φ hj.choose, hvB⟩
        · exact Or.inl ⟨q, hq⟩
    · rintro (⟨q, hvB⟩ | hvU)
      · by_cases hj : ∃ j : Fin t, φ j = q
        · by_cases hvy : v = yOf (φ hj.choose)
          · exact Or.inl ⟨hj.choose, hvy.symm⟩
          · refine Or.inr ⟨q, ?_⟩
            simp only [hj, ↓reduceDIte, hswapF_int hj.choose, mem_insert, mem_erase]
            exact Or.inr ⟨hvy, hj.choose_spec.symm ▸ hvB⟩
        · exact Or.inr ⟨q, by simp [hj, hvB]⟩
      · let j : Fin t := u_enum.symm ⟨v, hvU⟩
        refine Or.inr ⟨φ j, ?_⟩
        split_ifs with h''
        · rw [hswapF_int h''.choose, mem_insert, hφ_inj h''.choose_spec]
          exact Or.inl (congrArg Subtype.val (u_enum.apply_symm_apply ⟨v, hvU⟩)).symm
        · exact (h'' ⟨j, rfl⟩).elim

/-- Opaque parameter selection for `exists_orientedPath_absorber_of_many_true_runs`, avoiding nested
`let`-expression blowup during elaboration. -/
private lemma exists_dir_absorber_params {ν τ η γ_run : ℝ}
    (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτη : 2 * τ < η) (h4τ : 4 * τ < 1) (hγ0 : 0 < γ_run) :
    let ν'' : ℝ := min (ν ^ 2 / 2) ((η - 2 * τ) / 2)
    let K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
    let m_abs : ℕ := max 1 (Nat.ceil (1 / (2 * ν'')) + 1)
    let k_abs : ℕ := 2 * m_abs + 1
    let r_tup : ℕ := 1 + 4 * k_abs
    let V_per : ℕ := r_tup + (4 * m_abs + 1) * K_conn
    let step : ℕ := dirSwapLen ν τ η + K_conn
    ∃ (α_samp α_abs : ℝ) (n₀ : ℕ),
      0 < α_samp ∧ 0 < α_abs ∧
      α_samp ≤ ((ν'' / 2) ^ r_tup) / (16 * (r_tup : ℝ) ^ 2) ∧
      α_samp * (step : ℝ) ≤ γ_run / 2 ∧
      α_samp * (V_per : ℝ) ≤ ν ^ 2 / 16 ∧
      α_samp * (V_per : ℝ) ≤ (1 - 4 * τ) / 4 ∧
      α_abs ≤ ((ν'' / 2) ^ r_tup) * α_samp / 8 ∧
      α_abs * (step : ℝ) ≤ γ_run / 2 ∧
      α_abs ≤ η ^ 2 / 16 ∧ α_abs ≤ ν'' / 8 ∧
      α_abs ≤ ν ^ 2 / 64 ∧ α_abs ≤ (1 - 4 * τ) / 8 ∧ α_abs ≤ 1 / 2 ∧
      ∀ n : ℝ, (n₀ : ℝ) ≤ n →
        0 < n ∧ 32 / ν ^ 2 ≤ n ∧ 20 / (1 - 4 * τ) ≤ n ∧
        (K_conn : ℝ) ≤ ν ^ 3 * n / 4 ∧ 8 ≤ (η ^ 2 / 2) * n ∧
        4 * (k_abs : ℝ) + 4 ≤ (ν'' / 4) * n ∧ 2 / α_samp ≤ n ∧
        1000000 / (((ν'' / 2) ^ r_tup) ^ 6 * α_samp ^ 3) ≤ n := by
  intro ν'' K_conn m_abs k_abs r_tup V_per step
  have hη0 : 0 < η := by linarith
  have hν''0 : 0 < ν'' := lt_min (by positivity) (by linarith)
  have h1K : 1 ≤ K_conn := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hm1 : 1 ≤ m_abs := le_max_left 1 _
  have hr_pos : (0 : ℝ) < (r_tup : ℝ) := by positivity
  have hV_pos : (0 : ℝ) < (V_per : ℝ) := by positivity
  have hS_pos : (0 : ℝ) < (step : ℝ) := by
    have := twelve_le_dirSwapLen ν τ η hν0; positivity
  let c_tup : ℝ := (ν'' / 2) ^ r_tup
  have hc0 : 0 < c_tup := by positivity
  let α_samp : ℝ := min (c_tup / (16 * (r_tup : ℝ) ^ 2))
    (min (γ_run / (2 * (step : ℝ)))
      (min (ν ^ 2 / (16 * (V_per : ℝ))) ((1 - 4 * τ) / (4 * (V_per : ℝ)))))
  have hαs0 : 0 < α_samp := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (div_pos (sub_pos.mpr h4τ) (by positivity))))
  let α_abs : ℝ := min (c_tup * α_samp / 8)
    (min (γ_run / (2 * (step : ℝ)))
      (min (η ^ 2 / 16)
        (min (ν'' / 8) (min (ν ^ 2 / 64) (min ((1 - 4 * τ) / 8) (1 / 2))))))
  have hα0 : 0 < α_abs := lt_min (by positivity)
    (lt_min (by positivity)
      (lt_min (by positivity)
        (lt_min (by positivity)
          (lt_min (by positivity)
            (lt_min (div_pos (sub_pos.mpr h4τ) (by norm_num)) (by norm_num))))))
  let B : ℝ := max (32 / ν ^ 2)
    (max (20 / (1 - 4 * τ))
      (max (4 * (K_conn : ℝ) / ν ^ 3)
        (max (8 / (η ^ 2 / 2))
          (max ((4 * (k_abs : ℝ) + 4) / (ν'' / 4))
            (max (2 / α_samp) (1000000 / (c_tup ^ 6 * α_samp ^ 3)))))))
  have hmul_div : ∀ {a b c d : ℝ}, 0 < d → a ≤ b / (c * d) → a * d ≤ b / c := by
    intro a b c d hd h
    calc a * d ≤ (b / (c * d)) * d := mul_le_mul_of_nonneg_right h hd.le
      _ = (b / c) * (d / d) := by ring
      _ = b / c := by rw [div_self hd.ne', mul_one]
  refine ⟨α_samp, α_abs, Nat.ceil B + 1, hαs0, hα0, min_le_left _ _,
    hmul_div hS_pos ((min_le_right _ _).trans (min_le_left _ _)),
    hmul_div hV_pos ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    hmul_div hV_pos ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
    min_le_left _ _,
    hmul_div hS_pos ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))),
    fun n hn ↦ ?_⟩
  have hBn : B < n := by
    have : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    push_cast at hn; linarith
  have hB1 : 32 / ν ^ 2 ≤ n := (le_max_left _ _).trans hBn.le
  have hB2 := (le_max_right _ _).trans hBn.le
  have hB3 := (le_max_right _ _).trans hB2
  have hB4 := (le_max_right _ _).trans hB3
  have hB5 := (le_max_right _ _).trans hB4
  have hB6 := (le_max_right _ _).trans hB5
  refine ⟨lt_of_lt_of_le (by positivity) hB1, hB1, (le_max_left _ _).trans hB2, ?_,
    (div_le_iff₀ (by positivity : 0 < η ^ 2 / 2)).mp ((le_max_left _ _).trans hB4) |>.trans_eq
      (mul_comm _ _),
    (div_le_iff₀ (by positivity : 0 < ν'' / 4)).mp ((le_max_left _ _).trans hB5) |>.trans_eq
      (mul_comm _ _),
    (le_max_left _ _).trans hB6, (le_max_right _ _).trans hB6⟩
  have := (div_le_iff₀ (by positivity : 0 < ν ^ 3)).mp ((le_max_left _ _).trans hB3); linarith

/-- **Case 2a (all-`true`-run-rich absorber)**: if `dirs` has at least `γ_run * |V|` starting
positions of purely `true` runs of length `dirSwapLen ν τ η` (with `K_conn` margin on each side),
there exists an absorbing subset `S_abs` of size `L_I + 1 - t` starting at `v_start`. -/
private theorem exists_orientedPath_absorber_of_many_true_runs {ν τ η γ_run : ℝ}
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1) (hγ0 : 0 < γ_run) :
    ∃ (n₀ : ℕ) (α_abs : ℝ), 0 < α_abs ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
        n₀ ≤ Fintype.card V →
        (D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ) →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∀ (v_start : V) (L_I : ℕ),
          (L_I : ℝ) ≤ min (ν ^ 3 / 16) ((1 - 4 * τ) / 4) * (Fintype.card V : ℝ) →
          ∀ (dirs : Fin L_I → Bool),
            γ_run * (Fintype.card V : ℝ) ≤
              (#(constRunStarts (Nat.ceil (2 / ν ^ 3)) (dirSwapLen ν τ η) L_I dirs true) : ℝ) →
            ∀ (t : ℕ), 1 ≤ t → (t : ℝ) ≤ α_abs * (Fintype.card V : ℝ) →
              ∃ (S_abs : Finset V) (v_end : V),
                #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
                ∀ U : Finset V, Disjoint U S_abs → #U = t →
                  ∃ f : Fin (L_I + 1) → V,
                    Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
                    univ.image f = S_abs ∪ U ∧
                    ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
                      else D.Adj (f i.succ) (f i.castSucc) := by
  obtain ⟨α_samp, α_abs, n₀, hαs0, hα0, hαs_tup, hαs_step, hαs_nu, hαs_tau, hα_hit, hα_step,
      hα_eta, hα_nu'', hα_nu2, hα_tau, hα_half, hn_bounds⟩ :=
    exists_dir_absorber_params hν0 hντ hτη h4τ hγ0
  refine ⟨n₀, α_abs, hα0, ?_⟩
  intro V _ _ D hn0 hD hdeg v_start L_I hLI_ub dirs hruns t ht1 ht_ub
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set ν'' : ℝ := min (ν ^ 2 / 2) ((η - 2 * τ) / 2)
  set K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  set m_abs : ℕ := max 1 (Nat.ceil (1 / (2 * ν'')) + 1)
  set k_abs : ℕ := 2 * m_abs + 1
  set r_tup : ℕ := 1 + 4 * k_abs
  set C_per : ℕ := 4 * m_abs + 1
  set V_per : ℕ := r_tup + C_per * K_conn
  set L_swap : ℕ := dirSwapLen ν τ η
  set step : ℕ := L_swap + K_conn
  set c_tup : ℝ := (ν'' / 2) ^ r_tup
  have hν''0 : 0 < ν'' := lt_min (by positivity) (by linarith)
  have hm1 : 1 ≤ m_abs := le_max_left 1 _
  have hk_ge : Nat.ceil (1 / (2 * ν'')) + 2 ≤ k_abs := by
    have : Nat.ceil (1 / (2 * ν'')) + 1 ≤ m_abs := le_max_right 1 _
    dsimp [k_abs]; omega
  have hk1 : 1 ≤ k_abs := by omega
  have hr_tup : 1 ≤ r_tup := by omega
  have h1K : 1 ≤ K_conn := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hc0 : 0 < c_tup := by positivity
  have hc1 : c_tup ≤ 1 := pow_le_one₀ (by positivity) (by
    have hν''_le : ν'' ≤ 1 / 32 := (min_le_left _ _).trans (by nlinarith)
    linarith)
  obtain ⟨hn_pos, hn_nu, hn_tau, hn_K, hn_eta, hn_kabs, hn_αs, hn_big⟩ :=
    hn_bounds n (Nat.cast_le.mpr hn0)
  have : Nonempty V := ⟨v_start⟩
  have hexp : D.IsRobustExpander ν'' ν'' (2 * τ) :=
    isRobustExpander_of_symm hD hdeg hν0 hν4 hντ hτη hντη
  have ht_eta : (t : ℝ) ≤ (η ^ 2 / 16) * n :=
    ht_ub.trans (mul_le_mul_of_nonneg_right hα_eta hn_pos.le)
  have ht_nu'' : (t : ℝ) ≤ (ν'' / 8) * n :=
    ht_ub.trans (mul_le_mul_of_nonneg_right hα_nu'' hn_pos.le)
  have ht_nu2 : (t : ℝ) ≤ (ν ^ 2 / 64) * n :=
    ht_ub.trans (mul_le_mul_of_nonneg_right hα_nu2 hn_pos.le)
  have ht_tau : (t : ℝ) ≤ ((1 - 4 * τ) / 8) * n :=
    ht_ub.trans (mul_le_mul_of_nonneg_right hα_tau hn_pos.le)
  have ht_half : (t : ℝ) ≤ n / 2 := by
    have := ht_ub.trans (mul_le_mul_of_nonneg_right hα_half hn_pos.le); linarith
  obtain ⟨c_gap, d_gap, hc_inj, hd_inj, hcd_ne, hcd_av0, hcd_common⟩ :=
    exists_disjoint_twoStepCommon_pairs D.Adj D.Adj (γ := η) (by linarith)
      (fun c ↦ by
        rw [← D.outDegree_eq_card_filter c]; exact (real_le_minSemidegree_iff.mp hdeg c).1)
      (fun y ↦ by
        rw [← D.outDegree_eq_card_filter y]; exact (real_le_minSemidegree_iff.mp hdeg y).1)
      {v_start} t (by rw [card_singleton]; linarith)
  let B₀ : Finset V := insert v_start (univ.image c_gap ∪ univ.image d_gap)
  have hB₀_card : (#B₀ : ℝ) ≤ 2 * (t : ℝ) + 1 := by
    have hc_le : #(univ.image c_gap) ≤ t :=
      card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have hd_le : #(univ.image d_gap) ≤ t :=
      card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have h1 : #B₀ ≤ (t + t) + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add hc_le hd_le)) 1)
    exact_mod_cast (by omega : #B₀ ≤ 2 * t + 1)
  have hB₀_tup : (#B₀ : ℝ) + 4 * (k_abs : ℝ) + 2 ≤ (ν'' / 2) * n := by linarith
  have hν''_eta2 : ν'' ≤ η ^ 2 / 2 := by
    have h1 : ν'' ≤ ν ^ 2 / 2 := min_le_left _ _
    have h2 : τ * η ≤ η ^ 2 / 2 := by nlinarith
    linarith
  let 𝒢 : V × Fin t → Finset (Fin r_tup → V) := fun ι ↦
    univ.filter (IsDirSwapTuple D hk1 ι.1 (c_gap ι.2) (d_gap ι.2) B₀)
  have h𝒢_card : ∀ ι : V × Fin t, c_tup * n ^ r_tup ≤ (#(𝒢 ι) : ℝ) := fun ⟨w, j⟩ ↦ by
    obtain ⟨S, hS_sub, hS_lb⟩ := card_dirSwapTuples_ge hexp hdeg hν''0
      (by have : ν'' ≤ (η - 2 * τ) / 2 := min_le_right _ _; linarith)
      hν''_eta2 h4τ (lt_of_lt_of_le hν0 hντ) hk_ge B₀ hB₀_tup w (c_gap j) (d_gap j)
      (hcd_common j)
    exact hS_lb.trans (Nat.cast_le.mpr
      (card_le_card fun g hg ↦ mem_filter.mpr ⟨mem_univ _, hS_sub g hg⟩))
  obtain ⟨ℱ, hℱ_ub, hℱ_inj, hℱ_disj, hℱ_hit⟩ :=
    exists_disjoint_tuple_family hr_tup hc0 hc1 hαs0 hαs_tup 𝒢
      (fun ι g hg ↦ by have h := (mem_filter.mp hg).2; rw [isDirSwapTuple_def] at h; exact h.1)
      h𝒢_card
      (by
        rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        calc n * (t : ℝ) ≤ n * n := mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
          _ = n ^ 2 := (sq n).symm)
      hn_αs hn_big
  let ℱ' : Finset (Fin r_tup → V) := ℱ.filter fun g ↦ ∃ ι : V × Fin t, g ∈ 𝒢 ι
  have hℱ'_hit : ∀ ι : V × Fin t, (c_tup * α_samp / 8) * n ≤ (#(ℱ' ∩ 𝒢 ι) : ℝ) := fun ι ↦ by
    have heq : ℱ' ∩ 𝒢 ι = ℱ ∩ 𝒢 ι := by
      ext g; simp only [ℱ', mem_inter, mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ι, h2⟩, h2⟩⟩
    rw [heq]; exact hℱ_hit ι
  have hℱ'_ub : (#ℱ' : ℝ) ≤ α_samp * n :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ ℱ))).trans hℱ_ub
  let Q : ℕ := #ℱ'
  let eℱ : Fin Q ≃ ℱ' := (finCongr (Fintype.card_coe ℱ').symm).trans (Fintype.equivFin ℱ').symm
  have hQ_pos : 0 < Q := by
    have h1 : (t : ℝ) ≤ (#(ℱ' ∩ 𝒢 (v_start, ⟨0, by omega⟩)) : ℝ) :=
      (ht_ub.trans (mul_le_mul_of_nonneg_right hα_hit hn_pos.le)).trans
        (hℱ'_hit (v_start, ⟨0, by omega⟩))
    have h2 := card_le_card (inter_subset_left (s₁ := ℱ') (s₂ := 𝒢 (v_start, ⟨0, by omega⟩)))
    have : 1 ≤ #(ℱ' ∩ 𝒢 (v_start, ⟨0, by omega⟩)) := ht1.trans (Nat.cast_le (α := ℝ).mp h1)
    omega
  have hg_disj_eq : ∀ {q₁ q₂ : Fin Q} {p₁ p₂ : Fin r_tup},
      (eℱ q₁).val p₁ = (eℱ q₂).val p₂ → q₁ = q₂ ∧ p₁ = p₂ := fun {q₁ q₂ p₁ p₂} hEq ↦ by
    by_cases hq : q₁ = q₂
    · subst hq; exact ⟨rfl, hℱ_inj (eℱ q₁).val (filter_subset _ _ (eℱ q₁).property) hEq⟩
    · exfalso
      have hne : (eℱ q₁).val ≠ (eℱ q₂).val := fun h ↦ hq (eℱ.injective (Subtype.ext h))
      exact hℱ_disj (eℱ q₁).val (filter_subset _ _ (eℱ q₁).property)
        (eℱ q₂).val (filter_subset _ _ (eℱ q₂).property) hne p₁ p₂ hEq
  let R_conn : ℕ := Q * C_per
  let qIdx : Fin R_conn → Fin Q := fun s ↦
    ⟨s.val / C_per, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq s.isLt (Nat.mul_comm Q C_per))⟩
  let cIdx : Fin R_conn → Fin C_per := fun s ↦ ⟨s.val % C_per, Nat.mod_lt _ (by omega)⟩
  let connU : Fin R_conn → V := fun s ↦
    let q := qIdx s; let c := (cIdx s).val
    if c < 2 * m_abs then (eℱ q).val ⟨1 + (2 * c + 1), by omega⟩
    else if c = 2 * m_abs then (eℱ q).val ⟨1 + (4 * m_abs + 1), by omega⟩
    else (eℱ q).val ⟨1 + 2 * k_abs + (2 * (c - (2 * m_abs + 1)) + 1), by omega⟩
  let connV : Fin R_conn → V := fun s ↦
    let q := qIdx s; let c := (cIdx s).val
    if c < 2 * m_abs then (eℱ q).val ⟨1 + (2 * c + 2), by omega⟩
    else if c = 2 * m_abs then (eℱ q).val ⟨1 + 2 * k_abs, by omega⟩
    else (eℱ q).val ⟨1 + 2 * k_abs + (2 * (c - (2 * m_abs + 1)) + 2), by omega⟩
  have hconn_ne : ∀ s : Fin R_conn, connU s ≠ connV s := fun s hEq ↦ by
    dsimp only [connU, connV] at hEq; split_ifs at hEq with h1 h2
    all_goals (have hp := congrArg Fin.val (hg_disj_eq hEq).2; dsimp [k_abs] at hp; omega)
  let ResTup : Finset V := B₀ ∪ univ.biUnion fun q : Fin Q ↦ univ.image (eℱ q).val
  have hResTup_card : (#ResTup : ℝ) + (∑ _s : Fin R_conn, (K_conn : ℝ)) ≤
      (#B₀ : ℝ) + (Q : ℝ) * (V_per : ℝ) := by
    have h1 : #ResTup ≤ #B₀ + Q * r_tup := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine card_biUnion_le.trans ?_
      exact (sum_le_sum fun _ _ ↦ card_image_le.trans_eq
        (by rw [card_univ, Fintype.card_fin])).trans_eq (by simp)
    have h2 : ∑ _s : Fin R_conn, (K_conn : ℝ) = (Q : ℝ) * (C_per : ℝ) * (K_conn : ℝ) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [R_conn]; push_cast; ring
    have h1r : (#ResTup : ℝ) ≤ (#B₀ : ℝ) + (Q : ℝ) * (r_tup : ℝ) := by exact_mod_cast h1
    rw [h2]; dsimp [V_per]; push_cast; linarith
  have hQV_nu : (Q : ℝ) * (V_per : ℝ) ≤ (ν ^ 2 / 16) * n := calc
    (Q : ℝ) * (V_per : ℝ) ≤ (α_samp * n) * (V_per : ℝ) :=
      mul_le_mul_of_nonneg_right hℱ'_ub (Nat.cast_nonneg _)
    _ = (α_samp * (V_per : ℝ)) * n := by ring
    _ ≤ (ν ^ 2 / 16) * n := mul_le_mul_of_nonneg_right hαs_nu hn_pos.le
  have hQV_tau : (Q : ℝ) * (V_per : ℝ) ≤ ((1 - 4 * τ) / 4) * n := calc
    (Q : ℝ) * (V_per : ℝ) ≤ (α_samp * n) * (V_per : ℝ) :=
      mul_le_mul_of_nonneg_right hℱ'_ub (Nat.cast_nonneg _)
    _ = (α_samp * (V_per : ℝ)) * n := by ring
    _ ≤ ((1 - 4 * τ) / 4) * n := mul_le_mul_of_nonneg_right hαs_tau hn_pos.le
  have hF_nu : (#ResTup : ℝ) + ∑ _s : Fin R_conn, (K_conn : ℝ) ≤ (ν ^ 2 / 8) * n := by
    have := (div_le_iff₀ (by positivity : 0 < ν ^ 2)).mp hn_nu; linarith
  have hF_tau : (#ResTup : ℝ) + (∑ _s : Fin R_conn, (K_conn : ℝ)) + 3 ≤ (1 - 4 * τ) * n := by
    have := (div_le_iff₀ (sub_pos.mpr h4τ)).mp hn_tau; linarith
  obtain ⟨Pconn, hPconn_ok, hPconn_disj⟩ :=
    exists_connector_family hD hdeg hν0 hν4 hντ hτη hντη h4τ
      R_conn (fun _ ↦ K_conn) (fun _ _ ↦ true) connU connV ResTup hconn_ne
      (fun _ ↦ le_rfl) (fun _ ↦ hn_K) hF_nu hF_tau
  let S_runs := constRunStarts K_conn L_swap L_I dirs true
  have hS_runs_lb : (t + Q) * step ≤ #S_runs := by
    have ht_step : (t : ℝ) * (step : ℝ) ≤ (γ_run / 2) * n := calc
      (t : ℝ) * (step : ℝ) ≤ (α_abs * n) * (step : ℝ) :=
        mul_le_mul_of_nonneg_right ht_ub (Nat.cast_nonneg _)
      _ = (α_abs * (step : ℝ)) * n := by ring
      _ ≤ (γ_run / 2) * n := mul_le_mul_of_nonneg_right hα_step hn_pos.le
    have hQ_step : (Q : ℝ) * (step : ℝ) ≤ (γ_run / 2) * n := calc
      (Q : ℝ) * (step : ℝ) ≤ (α_samp * n) * (step : ℝ) :=
        mul_le_mul_of_nonneg_right hℱ'_ub (Nat.cast_nonneg _)
      _ = (α_samp * (step : ℝ)) * n := by ring
      _ ≤ (γ_run / 2) * n := mul_le_mul_of_nonneg_right hαs_step hn_pos.le
    exact Nat.cast_le (α := ℝ).mp (calc
      (((t + Q) * step : ℕ) : ℝ) = (t : ℝ) * (step : ℝ) + (Q : ℝ) * (step : ℝ) := by
        push_cast; ring
      _ ≤ (γ_run / 2) * n + (γ_run / 2) * n := add_le_add ht_step hQ_step
      _ = γ_run * n := by ring
      _ ≤ (#S_runs : ℝ) := hruns)
  obtain ⟨q_pos, hq_mem, hq_gap⟩ := exists_spaced_fin_of_finset
    (by have := twelve_le_dirSwapLen ν τ η hν0; dsimp [step, L_swap]; omega : 1 ≤ step)
    (t + Q) S_runs hS_runs_lb
  refine dir_absorber_of_family hD hdeg hν0 hν4 hντ hτη hντη h4τ ht1 hm1 hQ_pos
    (by have := mul_le_mul_of_nonneg_right (min_le_left (ν ^ 3 / 16) ((1 - 4 * τ) / 4)) hn_pos.le
        linarith)
    (by have := mul_le_mul_of_nonneg_right (min_le_right (ν ^ 3 / 16) ((1 - 4 * τ) / 4)) hn_pos.le
        have := (div_le_iff₀ (sub_pos.mpr h4τ)).mp hn_tau; linarith)
    hn_nu dirs v_start c_gap d_gap hc_inj hd_inj hcd_ne hcd_av0 (fun q ↦ (eℱ q).val)
    (fun q p ↦ by
      obtain ⟨ι, hι⟩ := (mem_filter.mp (eℱ q).property).2
      have h := (mem_filter.mp hι).2
      rw [isDirSwapTuple_def] at h
      exact (h.2.1 p).2)
    hg_disj_eq
    (fun q ↦ by
      obtain ⟨⟨w, j⟩, hι⟩ := (mem_filter.mp (eℱ q).property).2; exact ⟨w, j, (mem_filter.mp hι).2⟩)
    (fun w j ↦ by
      refine ⟨univ.filter fun q : Fin Q ↦ (eℱ q).val ∈ 𝒢 (w, j), ?_,
        fun q hq ↦ (mem_filter.mp (mem_filter.mp hq).2).2⟩
      have hbij : #(univ.filter fun q : Fin Q ↦ (eℱ q).val ∈ 𝒢 (w, j)) = #(ℱ' ∩ 𝒢 (w, j)) :=
        card_bij (fun q _ ↦ (eℱ q).val)
          (fun q hq ↦ mem_inter.mpr ⟨(eℱ q).property, (mem_filter.mp hq).2⟩)
          (fun _ _ _ _ h ↦ eℱ.injective (Subtype.ext h))
          (fun g hg ↦ ⟨eℱ.symm ⟨g, (mem_inter.mp hg).1⟩,
            mem_filter.mpr ⟨mem_univ _, by rw [eℱ.apply_symm_apply]; exact (mem_inter.mp hg).2⟩,
            congrArg Subtype.val (eℱ.apply_symm_apply ⟨g, (mem_inter.mp hg).1⟩)⟩)
      rw [hbij]
      exact Nat.cast_le (α := ℝ).mp
        ((ht_ub.trans (mul_le_mul_of_nonneg_right hα_hit hn_pos.le)).trans (hℱ'_hit (w, j))))
    Pconn (fun s ↦ (hPconn_ok s).1)
    (fun q c ↦ by
      let s : Fin R_conn := ⟨q.val * C_per + c.val, by
        have h1 := Nat.mul_le_mul_right C_per (Nat.succ_le_of_lt q.isLt)
        rw [Nat.succ_mul] at h1; dsimp [R_conn]; omega⟩
      have hqs : qIdx s = q := Fin.ext (by
        dsimp [qIdx, s]
        rw [mul_comm q.val C_per, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, add_zero])
      have hcs : cIdx s = c := Fin.ext (by
        dsimp [cIdx, s]; rw [mul_comm q.val C_per, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt])
      have h1 := (hPconn_ok s).2.1
      have h2 := (hPconn_ok s).2.2.1
      have hcv : (cIdx s).val = c.val := congrArg Fin.val hcs
      dsimp only [connU] at h1
      dsimp only [connV] at h2
      rw [hqs] at h1 h2
      by_cases hc1 : c.val < 2 * m_abs
      · have hc1' : (cIdx s).val < 2 * m_abs := hcv ▸ hc1
        refine ⟨?_, ?_⟩
        · rw [h1]; simp only [hc1, hc1', ↓reduceIte]
          exact congrArg (eℱ q).val (Fin.ext (by dsimp only; rw [hcv]))
        · rw [h2]; simp only [hc1, hc1', ↓reduceIte]
          exact congrArg (eℱ q).val (Fin.ext (by dsimp only; rw [hcv]))
      · have hc1' : ¬ (cIdx s).val < 2 * m_abs := hcv ▸ hc1
        by_cases hc2 : c.val = 2 * m_abs
        · have hc2' : (cIdx s).val = 2 * m_abs := hcv ▸ hc2
          refine ⟨?_, ?_⟩
          · rw [h1]; simp only [hc2, hc2', Nat.lt_irrefl, ↓reduceIte]
          · rw [h2]; simp only [hc2, hc2', Nat.lt_irrefl, ↓reduceIte]
            exact congrArg (eℱ q).val (Fin.ext rfl)
        · have hc2' : (cIdx s).val ≠ 2 * m_abs := hcv ▸ hc2
          refine ⟨?_, ?_⟩
          · rw [h1]; simp only [hc1, hc1', hc2, hc2', ↓reduceIte]
            exact congrArg (eℱ q).val (Fin.ext (by dsimp only [k_abs]; rw [hcv]))
          · rw [h2]; simp only [hc1, hc1', hc2, hc2', ↓reduceIte]
            exact congrArg (eℱ q).val (Fin.ext (by dsimp only [k_abs]; rw [hcv])))
    (fun s r ↦ (hPconn_ok s).2.2.2.1 r)
    (fun s v hv ↦ (hPconn_ok s).2.2.2.2 v hv)
    hPconn_disj q_pos hq_gap
    (fun m ↦ (mem_constRunStarts_iff.mp (hq_mem m)).1.1)
    (fun m ↦ by
      have h : q_pos m < L_I + 1 - (L_swap + K_conn) := (mem_constRunStarts_iff.mp (hq_mem m)).1.2
      have hLswap_eq : L_swap =
          2 * (2 * m_abs * (K_conn + 1) + 1) + K_conn + 1 := rfl
      rw [← hLswap_eq]
      change q_pos m + L_swap + K_conn ≤ L_I
      omega)
    (fun m r hr h ↦ (mem_constRunStarts_iff.mp (hq_mem m)).2 ⟨r, hr⟩ h)

/-- **Case 2 (switch-poor oriented-path absorber)**: if `δ₁ * |V| ≤ L_I ≤ min (ν^3 / 16)
((1 - 4 * τ) / 4) * |V|` and `dirs` has at most `(δ₁ / (4 * L_swap)) * |V|` direction switches,
there exists an absorbing subset `S_abs` of size `L_I + 1 - t` starting at `v_start`. -/
theorem exists_orientedPath_absorber_of_few_switches {ν τ η δ₁ : ℝ}
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1) (hδ₁ : 0 < δ₁) :
    ∃ (n₀ : ℕ) (γ_sw α_abs : ℝ), 0 < γ_sw ∧ 0 < α_abs ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
        n₀ ≤ Fintype.card V →
        (D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ) →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∀ (v_start : V) (L_I : ℕ),
          δ₁ * (Fintype.card V : ℝ) ≤ (L_I : ℝ) →
          (L_I : ℝ) ≤ min (ν ^ 3 / 16) ((1 - 4 * τ) / 4) * (Fintype.card V : ℝ) →
          ∀ (dirs : Fin L_I → Bool),
            (#(switchPositions L_I dirs) : ℝ) ≤ γ_sw * (Fintype.card V : ℝ) →
            ∀ (t : ℕ), 1 ≤ t → (t : ℝ) ≤ α_abs * (Fintype.card V : ℝ) →
              ∃ (S_abs : Finset V) (v_end : V),
                #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
                ∀ U : Finset V, Disjoint U S_abs → #U = t →
                  ∃ f : Fin (L_I + 1) → V,
                    Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
                    univ.image f = S_abs ∪ U ∧
                    ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
                      else D.Adj (f i.succ) (f i.castSucc) := by
  let K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  let W : ℕ := dirSwapLen ν τ η
  have hW_ge12 : 12 ≤ W := twelve_le_dirSwapLen ν τ η hν0
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  let γ_sw : ℝ := δ₁ / (4 * (W : ℝ))
  have hγ_sw0 : 0 < γ_sw := by positivity
  obtain ⟨n₁, α_abs, hα0, htrue_thm⟩ :=
    exists_orientedPath_absorber_of_many_true_runs hν0 hν4 hντ hτη hντη h4τ
      (show 0 < δ₁ / 4 by linarith)
  let n_margin : ℕ := Nat.ceil (((W : ℝ) + 2 * (K_conn : ℝ)) / (δ₁ / 4)) + 1
  refine ⟨max n₁ n_margin, γ_sw, α_abs, hγ_sw0, hα0, ?_⟩
  intro V _ _ D hn0 hD hdeg v_start L_I hLI_lo hLI_hi dirs hsw t ht1 ht_ub
  set n : ℝ := (Fintype.card V : ℝ)
  have hn1 : n₁ ≤ Fintype.card V := (le_max_left _ _).trans hn0
  have hn_m : ((W : ℝ) + 2 * (K_conn : ℝ)) / (δ₁ / 4) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by have := (le_max_right n₁ n_margin).trans hn0; omega))
  have hmargin : (W : ℝ) + 2 * (K_conn : ℝ) ≤ (δ₁ / 4) * n := by
    have := (div_le_iff₀ (show 0 < δ₁ / 4 by linarith)).mp hn_m; linarith
  have hsw_W : (#(switchPositions L_I dirs) : ℝ) * (W : ℝ) ≤ (δ₁ / 4) * n := by
    calc (#(switchPositions L_I dirs) : ℝ) * (W : ℝ)
        ≤ (δ₁ / (4 * (W : ℝ))) * n * (W : ℝ) := mul_le_mul_of_nonneg_right hsw hW_pos.le
      _ = (δ₁ / 4) * n * ((W : ℝ) / (W : ℝ)) := by ring
      _ = (δ₁ / 4) * n := by rw [div_self hW_pos.ne', mul_one]
  have hsum : (L_I : ℝ) ≤ (#(constRunStarts K_conn W L_I dirs true) : ℝ) +
      (#(constRunStarts K_conn W L_I dirs false) : ℝ) +
      (#(switchPositions L_I dirs) : ℝ) * (W : ℝ) + ((W : ℝ) + 2 * (K_conn : ℝ)) := by
    exact_mod_cast card_constRunStarts_true_add_false_ge K_conn W L_I (by omega) dirs
  by_cases htrue : (δ₁ / 4) * n ≤ (#(constRunStarts K_conn W L_I dirs true) : ℝ)
  · exact htrue_thm D hn1 hD hdeg v_start L_I hLI_hi dirs htrue t ht1 ht_ub
  · have hfalse : (δ₁ / 4) * n ≤
        (#(constRunStarts K_conn W L_I (fun i ↦ !dirs i) true) : ℝ) := by
      rw [constRunStarts_not]; simp only [Bool.not_true]; linarith
    have hDrev : D.reverse.IsRobustOutExpander ν τ ∨ D.reverse.reverse.IsRobustOutExpander ν τ := by
      rw [reverse_reverse]; exact hD.symm
    obtain ⟨S_abs, v_end, hcard, hst, hend, hne, habs⟩ :=
      htrue_thm D.reverse hn1 hDrev (by rwa [minSemidegree_reverse]) v_start L_I hLI_hi
        (fun i ↦ !dirs i) hfalse t ht1 ht_ub
    refine ⟨S_abs, v_end, hcard, hst, hend, hne, fun U hUd hUc ↦ ?_⟩
    obtain ⟨f, hfinj, hf0, hfL, hfimg, hfadj⟩ := habs U hUd hUc
    refine ⟨f, hfinj, hf0, hfL, hfimg, fun i ↦ ?_⟩
    have hi := hfadj i; cases hd : dirs i <;> simpa [hd] using hi

/-- **Unified Oriented-Path Absorbing Theorem** (under standard Lean axioms): for any robust `(ν,
τ)`-out-expander
(or in-expander) `D` on `V` with linear minimum semidegree `δ^0(D) ≥ η * |V|`, any prescribed start
vertex `v_start`, any orientation pattern `dirs : Fin L_I → Bool` of linear length
`δ₁ * |V| ≤ L_I ≤ min (ν ^ 3 / 16) ((1 - 4 * τ) / 4) * |V|`, and any `1 ≤ t ≤ α_abs * |V|`, there
exists an absorbing subset `S_abs ⊆ V` of size `L_I + 1 - t` containing `v_start` and a distinct
`v_end` such that for every `t`-set `U` disjoint from `S_abs`, `S_abs ∪ U` is spanned by an
injective copy of `orientedPath L_I dirs` from `v_start` to `v_end`. -/
theorem exists_orientedPath_absorber {ν τ η δ₁ : ℝ}
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1) (hδ₁ : 0 < δ₁) :
    ∃ (n₀ : ℕ) (α_abs : ℝ), 0 < α_abs ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
        n₀ ≤ Fintype.card V →
        (D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ) →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∀ (v_start : V) (L_I : ℕ),
          δ₁ * (Fintype.card V : ℝ) ≤ (L_I : ℝ) →
          (L_I : ℝ) ≤ min (ν ^ 3 / 16) ((1 - 4 * τ) / 4) * (Fintype.card V : ℝ) →
          ∀ (dirs : Fin L_I → Bool) (t : ℕ),
            1 ≤ t → (t : ℝ) ≤ α_abs * (Fintype.card V : ℝ) →
            ∃ (S_abs : Finset V) (v_end : V),
              #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
              ∀ U : Finset V, Disjoint U S_abs → #U = t →
                ∃ f : Fin (L_I + 1) → V,
                  Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
                  univ.image f = S_abs ∪ U ∧
                  ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
                    else D.Adj (f i.succ) (f i.castSucc) := by
  obtain ⟨n₂, γ_sw, α₂, hγ_sw0, hα₂0, hfew⟩ :=
    exists_orientedPath_absorber_of_few_switches hν0 hν4 hντ hτη hντη h4τ hδ₁
  obtain ⟨n₁, α₁, hα₁0, hmany⟩ :=
    exists_orientedPath_absorber_of_many_switches hν0 hν4 hντ hτη hντη h4τ hγ_sw0
  refine ⟨max n₁ n₂, min α₁ α₂, lt_min hα₁0 hα₂0, ?_⟩
  intro V _ _ D hn0 hD hdeg v_start L_I hLI_lo hLI_hi dirs t ht1 ht_ub
  have hn1 : n₁ ≤ Fintype.card V := (le_max_left _ _).trans hn0
  have hn2 : n₂ ≤ Fintype.card V := (le_max_right _ _).trans hn0
  have ht1' : (t : ℝ) ≤ α₁ * (Fintype.card V : ℝ) :=
    ht_ub.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have ht2' : (t : ℝ) ≤ α₂ * (Fintype.card V : ℝ) :=
    ht_ub.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  by_cases hsw : γ_sw * (Fintype.card V : ℝ) ≤ (#(switchPositions L_I dirs) : ℝ)
  · exact hmany D hn1 hD hdeg v_start L_I hLI_hi dirs hsw t ht1 ht1'
  · exact hfew D hn2 hD hdeg v_start L_I hLI_lo hLI_hi dirs (le_of_not_ge hsw) t ht1 ht2'

end DirectedAndMasterAbsorber

/-! ### Section 2: Non-Vacuity and Non-Tautology Witnesses -/

section DirectedWitnesses

/-- Positive witness: every all-`true` orientation of length `5` has a length-`2` `true`-run
starting at `1` with margin `1`. -/
theorem mem_constRunStarts_allTrue_fin5 :
    1 ∈ constRunStarts 1 2 5 (fun _ : Fin 5 ↦ true) true := by
  simp [mem_constRunStarts_iff]

/-- Negative witness: an all-`true` orientation has no `false`-runs of length `2`. -/
theorem constRunStarts_allTrue_false_empty (K_conn L_I : ℕ) :
    constRunStarts K_conn 2 L_I (fun _ : Fin L_I ↦ true) false = ∅ := by
  ext x; simp only [mem_constRunStarts_iff, notMem_empty, iff_false]
  rintro ⟨⟨_, hx⟩, hall⟩
  have hlt : x + 0 < L_I := by omega
  have := hall ⟨0, by omega⟩ hlt
  simp at this

end DirectedWitnesses

end Digraph
