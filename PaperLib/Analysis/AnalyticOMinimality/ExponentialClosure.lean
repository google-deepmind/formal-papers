module

public import PaperLib.Analysis.AnalyticOMinimality.ExponentialField
import Mathlib.Order.Zorn

/-!
# Exponential Closure and Fundamental Lemma 1 for $\mathbb{R}_{\mathrm{an},\exp,\log}^*$

This module proves **Fundamental Lemma 1** of van den Dries–Macintyre–Marker (1994),
*The elementary theory of restricted analytic fields with exponentiation* (*Ann. of Math.* 140(1),
183–205), §3:

* Given ordered-field models `M, N` of
  `(realExpansionTheory anStarExpLogFamily).universalConsequences` equipped with their
  `anStarToExpLog`-reducts, a `logM`-closed `L_an^*`-substructure `B ≤ M`, and an
  `L_an^*`-embedding `f : B ↪[L_an^*] N` preserving `logM`, there exist an
  `L_{an,exp,log}^*`-substructure `E ≤ M` containing `B` and an
  `L_{an,exp,log}^*`-embedding `g : E ↪[L_{an,exp,log}^*] N` extending `f`
  (`Real.exists_expClosed_embedding_extension`).

No saturation hypothesis is needed on `N`.

## Main Declarations

* `Real.exists_expClosed_embedding_extension`
-/

public section

universe w w'

namespace Real

open FirstOrder Language Structure

private noncomputable abbrev L_anStar := realExpansion anStarFamily

private noncomputable abbrev L_expLog := realExpansion anStarExpLogFamily

private lemma chain_exists_common_mem {M : Type w} {α : Type*} [PartialOrder α]
    {c : Set α} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {S : α → Set M} (hmono : ∀ {p q}, p ≤ q → S p ⊆ S q) :
    ∀ {n : ℕ} (x : Fin n → M), (∀ i, ∃ p ∈ c, x i ∈ S p) →
      ∃ p ∈ c, ∀ i, x i ∈ S p := by
  intro n
  induction n with
  | zero =>
    intro _ _
    obtain ⟨p₀, hp₀⟩ := hne
    exact ⟨p₀, hp₀, fun i ↦ i.elim0⟩
  | succ k ih =>
    intro x hx
    obtain ⟨p₁, hp₁, h1⟩ := ih (fun i : Fin k ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    obtain ⟨p₂, hp₂, h2⟩ := hx (Fin.last k)
    rcases hc.total hp₁ hp₂ with hle | hle
    · refine ⟨p₂, hp₂, fun i ↦ Fin.lastCases h2 (fun j ↦ hmono hle (h1 j)) i⟩
    · refine ⟨p₁, hp₁, fun i ↦ Fin.lastCases (hmono hle h2) h1 i⟩

section FundamentalLemma1

variable {M : Type w} {N : Type w'}
  [LinearOrder M] [Field M] [IsStrictOrderedRing M]
  [(realExpansion anStarExpLogFamily).Structure M]
  [(realExpansion anStarExpLogFamily).OrderedStructure M]
  [RealExpansionField anStarExpLogFamily M]
  [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure M]
  [anStarToExpLog.IsExpansionOn M]
  [LinearOrder N] [Field N] [IsStrictOrderedRing N]
  [(realExpansion anStarExpLogFamily).Structure N]
  [(realExpansion anStarExpLogFamily).OrderedStructure N]
  [RealExpansionField anStarExpLogFamily N]
  [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
  [(realExpansion anStarFamily).Structure N]
  [anStarToExpLog.IsExpansionOn N]

private lemma exists_expStep_extension
    (D : (realExpansion anStarFamily).Substructure M)
    (h : D ↪[realExpansion anStarFamily] N)
    (hDlog : ∀ x ∈ D, logM x ∈ D)
    (hhlog : ∀ (x : D) (hx : logM (x : M) ∈ D), h ⟨logM (x : M), hx⟩ = logM (h x))
    {a : M} (haD : a ∈ D) (hbD : expM a ∉ D) :
    ∃ (D₁ : (realExpansion anStarFamily).Substructure M)
      (h₁ : D₁ ↪[realExpansion anStarFamily] N)
      (hDle : D ≤ D₁),
      expM a ∈ D₁ ∧
      (∀ x : D, h₁ ⟨(x : M), hDle x.property⟩ = h x) ∧
      (∀ y ∈ D₁, logM y ∈ D₁) ∧
      (∀ (y : D₁) (hy : logM (y : M) ∈ D₁), h₁ ⟨logM (y : M), hy⟩ = logM (h₁ y)) := by
  have hOrdM : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hUM : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hModM : M ⊨ realExpansionTheory anStarFamily := models_anStar_of_expLog
  have hOrdN : (realExpansion anStarFamily).OrderedStructure N := orderedStructure_anStar_of_expLog
  have hRefN : RealExpansionField anStarFamily N := realExpansionField_anStar_of_expLog (M := N)
  have hUN : N ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_anStar_universal_of_expLog
  have hModN : N ⊨ realExpansionTheory anStarFamily := models_anStar_of_expLog
  let b : M := expM a
  let aD : D := ⟨a, haD⟩
  let b' : N := expM (h aD)
  have hb_pos : 0 < b := expM_pos a
  have hb'_pos : 0 < b' := expM_pos (h aD)
  have hcut_lt : ∀ d : D, (d : M) < b ↔ h d < b' := fun d ↦ by
    rcases le_or_gt (d : M) 0 with hd0 | hd0
    · have hhd0 : h d ≤ 0 := by
        rw [← embedding_map_zero h, embedding_le_iff h]; exact hd0
      exact iff_of_true (hd0.trans_lt hb_pos) (hhd0.trans_lt hb'_pos)
    · have hhd0 : 0 < h d := by
        rw [← embedding_map_zero h, embedding_lt_iff h]; exact hd0
      rw [← logM_lt_logM hd0 hb_pos, logM_expM, ← logM_lt_logM hhd0 hb'_pos, logM_expM]
      rw [← hhlog d (hDlog (d : M) d.property)]
      exact (embedding_lt_iff h ⟨logM (d : M), hDlog (d : M) d.property⟩ aD).symm
  have hcut_gt : ∀ d : D, b < (d : M) ↔ b' < h d := fun d ↦ by
    rcases le_or_gt (d : M) 0 with hd0 | hd0
    · have hhd0 : h d ≤ 0 := by
        rw [← embedding_map_zero h, embedding_le_iff h]; exact hd0
      exact iff_of_false (not_lt.mpr (hd0.trans hb_pos.le)) (not_lt.mpr (hhd0.trans hb'_pos.le))
    · have hhd0 : 0 < h d := by
        rw [← embedding_map_zero h, embedding_lt_iff h]; exact hd0
      rw [← logM_lt_logM hb_pos hd0, logM_expM, ← logM_lt_logM hb'_pos hhd0, logM_expM]
      rw [← hhlog d (hDlog (d : M) d.property)]
      exact (embedding_lt_iff h aD ⟨logM (d : M), hDlog (d : M) d.property⟩).symm
  let D₁ : L_anStar.Substructure M := Substructure.closure L_anStar ((D : Set M) ∪ {b})
  obtain ⟨h₁, hh₁_ext, hh₁_b⟩ := exists_embedding_adj_of_sameCut_anStar D h hcut_lt hcut_gt
  have hD_le : D ≤ D₁ := fun x hx ↦ Substructure.subset_closure (Or.inl hx)
  have hb_in : b ∈ D₁ := Substructure.subset_closure (Or.inr rfl)
  have hb_notVal : ¬ HasValIn (D : Set M) b := by
    intro hval
    obtain ⟨d, hdD, _, hvas⟩ := (hasValIn_iff_exists_valAsymp D).mp hval
    have hd_pos : 0 < d := valAsymp_same_sign (valAsymp_symm hvas) hb_pos
    have hinf : IsInfinitesimal (a - logM d) := by
      have h := (valAsymp_iff_isInfinitesimal_logM_sub hb_pos hd_pos).mp hvas
      rwa [logM_expM] at h
    have hbdd : IsBoundedVal (a - logM d) := isBoundedVal_of_isInfinitesimal hinf
    have hsub_mem : a - logM d ∈ D := substructure_sub_mem D haD (hDlog d hdD)
    have hexp_mem : expM (a - logM d) ∈ D := substructure_expM_mem_of_isBoundedVal D hsub_mem hbdd
    have hb_eq : expM a = d * expM (a - logM d) := by
      rw [expM_sub, expM_logM hd_pos, mul_div_cancel₀ _ hd_pos.ne']
    exact hbD (hb_eq ▸ substructure_mul_mem D hdD hexp_mem)
  have hlog_both : ∀ (y : M) (hyD₁ : y ∈ D₁), ∃ hylog : logM y ∈ D₁,
      h₁ ⟨logM y, hylog⟩ = logM (h₁ ⟨y, hyD₁⟩) := fun y hyD₁ ↦ by
    rcases le_or_gt y 0 with hy0 | hy0
    · have h0 : logM y = 0 := logM_of_nonpos hy0
      have hmem : logM y ∈ D₁ := h0 ▸ substructure_zero_mem D₁
      refine ⟨hmem, ?_⟩
      have h1y0 : h₁ ⟨y, hyD₁⟩ ≤ 0 := by
        rw [← embedding_map_zero h₁, embedding_le_iff h₁]; exact hy0
      rw [logM_of_nonpos h1y0]
      have hsub : (⟨logM y, hmem⟩ : D₁) = ⟨0, substructure_zero_mem D₁⟩ := Subtype.ext h0
      rw [hsub, embedding_map_zero h₁]
    · by_cases hval : HasValIn (D : Set M) y
      · obtain ⟨c, hcD, _, hvas⟩ := (hasValIn_iff_exists_valAsymp D).mp hval
        have hc_pos : 0 < c := valAsymp_same_sign (valAsymp_symm hvas) hy0
        have hcD₁ : c ∈ D₁ := hD_le hcD
        let u : M := y / c
        have huD₁ : u ∈ D₁ := substructure_div_mem anStarFamily_inv_mem D₁ hyD₁ hcD₁
        have hu1 : ValAsymp u 1 := by
          have h := valAsymp_div hvas (valAsymp_refl hc_pos.ne')
          rwa [div_self hc_pos.ne'] at h
        have hlogc_D : logM c ∈ D := hDlog c hcD
        have hlogc_D₁ : logM c ∈ D₁ := hD_le hlogc_D
        have hlogu_D₁ : logM u ∈ D₁ := substructure_logM_mem_of_valAsymp_one D₁ huD₁ hu1
        have hlogy_eq : logM y = logM c + logM u := by
          dsimp only [u]; rw [logM_div hy0 hc_pos]; ring
        have hlogy_D₁ : logM y ∈ D₁ := hlogy_eq ▸ substructure_add_mem D₁ hlogc_D₁ hlogu_D₁
        refine ⟨hlogy_D₁, ?_⟩
        have hsub : (⟨logM y, hlogy_D₁⟩ : D₁) =
            ⟨logM c + logM u, substructure_add_mem D₁ hlogc_D₁ hlogu_D₁⟩ := Subtype.ext hlogy_eq
        rw [hsub, embedding_map_add h₁ ⟨logM c, hlogc_D₁⟩ ⟨logM u, hlogu_D₁⟩]
        have h1_c : h₁ ⟨logM c, hlogc_D₁⟩ = logM (h₁ ⟨c, hcD₁⟩) := by
          rw [hh₁_ext ⟨logM c, hlogc_D⟩, hhlog ⟨c, hcD⟩ hlogc_D, hh₁_ext ⟨c, hcD⟩]
        have h1_u : h₁ ⟨logM u, hlogu_D₁⟩ = logM (h₁ ⟨u, huD₁⟩) :=
          embedding_map_logM_of_valAsymp_one h₁ (u := ⟨u, huD₁⟩) hu1 hlogu_D₁
        have h1u_eq : h₁ ⟨u, huD₁⟩ = h₁ ⟨y, hyD₁⟩ / h₁ ⟨c, hcD₁⟩ :=
          embedding_map_div anStarFamily_inv_mem h₁ ⟨y, hyD₁⟩ ⟨c, hcD₁⟩
        have h1y_pos : 0 < h₁ ⟨y, hyD₁⟩ := by
          rw [← embedding_map_zero h₁, embedding_lt_iff h₁]; exact hy0
        have h1c_pos : 0 < h₁ ⟨c, hcD₁⟩ := by
          rw [← embedding_map_zero h₁, embedding_lt_iff h₁]; exact hc_pos
        rw [h1_c, h1_u, h1u_eq, logM_div h1y_pos h1c_pos]
        ring
      · obtain ⟨d, hdD, c, hcD, hc0, q, _, hdNot, hvas⟩ :=
          valuationProperty_anStar D hyD₁ hy0.ne' hval
        have hlt_db : ValLt d b := by
          rcases valEquiv_or_valLt d b with hveq | hlt | hgt
          · exfalso
            have hd0 : d ≠ 0 := fun h0 ↦ hb_pos.ne' (by
              have h := valEquiv_ne_zero (valEquiv_symm hveq) hb_pos.ne'
              exact (h h0).elim)
            exact hb_notVal ⟨d, hdD, hd0, valEquiv_symm hveq⟩
          · exact hlt
          · exfalso
            have hneg_lt : ValLt b (-d) := by
              refine ⟨neg_ne_zero.mpr hgt.1, fun n ↦ ?_⟩
              simpa only [abs_neg] using hgt.2 n
            have has_bd : ValAsymp (b - d) (-d) := by
              have h := valAsymp_add_of_valLt hneg_lt
              rwa [neg_add_eq_sub] at h
            exact hdNot ⟨-d, substructure_neg_mem D hdD, neg_ne_zero.mpr hgt.1,
              valAsymp_valEquiv has_bd⟩
        have hneg_lt : ValLt (-d) b := by
          refine ⟨hlt_db.1, fun n ↦ ?_⟩
          simpa only [abs_neg] using hlt_db.2 n
        have hbd_vas : ValAsymp (b - d) b := by
          have h := valAsymp_add_of_valLt hneg_lt
          rwa [← sub_eq_add_neg] at h
        have hbd_pos : 0 < b - d := valAsymp_same_sign hbd_vas hb_pos
        have habs_vas : ValAsymp |b - d| b := by rwa [abs_of_pos hbd_pos]
        have hrp_vas := valAsymp_rpowM anStarFamily_root_mem (abs_pos.mpr hbd_pos.ne') hb_pos
          habs_vas q
        have hcp_vas : ValAsymp y (c * rpowM anStarFamily anStarFamily_root_mem b q) :=
          valAsymp_trans hvas (valAsymp_mul (valAsymp_refl hc0) hrp_vas)
        let p : M := rpowM anStarFamily anStarFamily_root_mem b q
        have hp_pos : 0 < p := rpowM_pos anStarFamily_root_mem hb_pos q
        have hcp_pos : 0 < c * p := valAsymp_same_sign (valAsymp_symm hcp_vas) hy0
        have hc_pos : 0 < c := (mul_pos_iff_of_pos_right hp_pos).mp hcp_pos
        have hcD₁ : c ∈ D₁ := hD_le hcD
        have hpD₁ : p ∈ D₁ :=
          substructure_rpowM_mem anStarFamily_root_mem anStarFamily_inv_mem D₁ hb_in q
        have hcpD₁ : c * p ∈ D₁ := substructure_mul_mem D₁ hcD₁ hpD₁
        let u : M := y / (c * p)
        have huD₁ : u ∈ D₁ := substructure_div_mem anStarFamily_inv_mem D₁ hyD₁ hcpD₁
        have hu1 : ValAsymp u 1 := by
          have h := valAsymp_div hcp_vas (valAsymp_refl hcp_pos.ne')
          rwa [div_self hcp_pos.ne'] at h
        have hlogc_D : logM c ∈ D := hDlog c hcD
        have hlogc_D₁ : logM c ∈ D₁ := hD_le hlogc_D
        have hqD : (q : M) ∈ D := substructure_ratCast_mem D q
        have hqa_D : (q : M) * a ∈ D := substructure_mul_mem D hqD haD
        have hqa_D₁ : (q : M) * a ∈ D₁ := hD_le hqa_D
        have hlogu_D₁ : logM u ∈ D₁ := substructure_logM_mem_of_valAsymp_one D₁ huD₁ hu1
        have hlogp_eq : logM p = (q : M) * a := by
          dsimp only [p]
          rw [rpowM_anStar_eq_expLog, logM_rpowM hb_pos q, logM_expM]
        have hlogy_eq : logM y = logM c + (q : M) * a + logM u := by
          dsimp only [u]
          rw [logM_div hy0 hcp_pos, logM_mul hc_pos hp_pos, hlogp_eq]
          ring
        have hlogy_D₁ : logM y ∈ D₁ :=
          hlogy_eq ▸ substructure_add_mem D₁ (substructure_add_mem D₁ hlogc_D₁ hqa_D₁) hlogu_D₁
        refine ⟨hlogy_D₁, ?_⟩
        have hsub : (⟨logM y, hlogy_D₁⟩ : D₁) =
            ⟨logM c + (q : M) * a + logM u,
              substructure_add_mem D₁ (substructure_add_mem D₁ hlogc_D₁ hqa_D₁) hlogu_D₁⟩ :=
          Subtype.ext hlogy_eq
        rw [hsub, embedding_map_add h₁ ⟨logM c + (q : M) * a,
            substructure_add_mem D₁ hlogc_D₁ hqa_D₁⟩ ⟨logM u, hlogu_D₁⟩,
          embedding_map_add h₁ ⟨logM c, hlogc_D₁⟩ ⟨(q : M) * a, hqa_D₁⟩]
        have h1_c : h₁ ⟨logM c, hlogc_D₁⟩ = logM (h₁ ⟨c, hcD₁⟩) := by
          rw [hh₁_ext ⟨logM c, hlogc_D⟩, hhlog ⟨c, hcD⟩ hlogc_D, hh₁_ext ⟨c, hcD⟩]
        have h1_q : h₁ ⟨(q : M), hD_le hqD⟩ = (q : N) := by
          have h := embedding_map_realEmbed h₁ (q : ℝ)
          have hsubq : (⟨(q : M), hD_le hqD⟩ : D₁) =
              ⟨dmmEmbed anStarFamily M q, substructure_realEmbed_mem D₁ q⟩ :=
            Subtype.ext (realEmbed_ratCast (F := anStarFamily) (M := M) q).symm
          rw [hsubq, h, realEmbed_ratCast]
        have h1_qa : h₁ ⟨(q : M) * a, hqa_D₁⟩ = (q : N) * h aD := by
          have h := embedding_map_mul h₁ ⟨(q : M), hD_le hqD⟩ ⟨a, hD_le haD⟩
          rw [h, h1_q, hh₁_ext aD]
        have h1_p : h₁ ⟨p, hpD₁⟩ = rpowM anStarExpLogFamily anStarExpLogFamily_root_mem b' q := by
          have h := embedding_map_rpowM_anStar h₁ ⟨b, hb_in⟩ q hpD₁
          rw [h, hh₁_b, rpowM_anStar_eq_expLog]
        have h1_u : h₁ ⟨logM u, hlogu_D₁⟩ = logM (h₁ ⟨u, huD₁⟩) :=
          embedding_map_logM_of_valAsymp_one h₁ (u := ⟨u, huD₁⟩) hu1 hlogu_D₁
        have h1u_eq : h₁ ⟨u, huD₁⟩ = h₁ ⟨y, hyD₁⟩ / (h₁ ⟨c, hcD₁⟩ * h₁ ⟨p, hpD₁⟩) := by
          have hdiv := embedding_map_div anStarFamily_inv_mem h₁ ⟨y, hyD₁⟩ ⟨c * p, hcpD₁⟩
          have hmul := embedding_map_mul h₁ ⟨c, hcD₁⟩ ⟨p, hpD₁⟩
          rwa [hmul] at hdiv
        have h1y_pos : 0 < h₁ ⟨y, hyD₁⟩ := by
          rw [← embedding_map_zero h₁, embedding_lt_iff h₁]; exact hy0
        have h1c_pos : 0 < h₁ ⟨c, hcD₁⟩ := by
          rw [← embedding_map_zero h₁, embedding_lt_iff h₁]; exact hc_pos
        have h1p_pos : 0 < h₁ ⟨p, hpD₁⟩ := by
          rw [h1_p]; exact rpowM_pos anStarExpLogFamily_root_mem hb'_pos q
        have hlog_1p : logM (h₁ ⟨p, hpD₁⟩) = (q : N) * h aD := by
          rw [h1_p, logM_rpowM hb'_pos q, logM_expM]
        rw [h1_c, h1_qa, ← hlog_1p, h1_u, h1u_eq, logM_div h1y_pos (mul_pos h1c_pos h1p_pos),
          logM_mul h1c_pos h1p_pos]
        ring
  exact ⟨D₁, h₁, hD_le, hb_in, fun x ↦ hh₁_ext x,
    fun y hy ↦ (hlog_both y hy).1, fun y _ ↦ (hlog_both y.val y.property).2⟩

private structure LogClosedExt
    (M : Type w) (N : Type w')
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [(realExpansion anStarExpLogFamily).Structure N]
    [(realExpansion anStarFamily).Structure N]
    (B : (realExpansion anStarFamily).Substructure M)
    (f : B ↪[realExpansion anStarFamily] N) where
  sub : (realExpansion anStarFamily).Substructure M
  emb : sub ↪[realExpansion anStarFamily] N
  base_le : B ≤ sub
  extends_base : ∀ a : B, emb ⟨(a : M), base_le a.property⟩ = f a
  log_closed : ∀ x ∈ sub, logM x ∈ sub
  map_log : ∀ (x : sub) (hx : logM (x : M) ∈ sub), emb ⟨logM (x : M), hx⟩ = logM (emb x)

private instance instPartialOrderLogClosedExt
    (M : Type w) (N : Type w')
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarFamily).Structure M]
    [(realExpansion anStarExpLogFamily).Structure N]
    [(realExpansion anStarFamily).Structure N]
    (B : (realExpansion anStarFamily).Substructure M)
    (f : B ↪[realExpansion anStarFamily] N) :
    PartialOrder (LogClosedExt M N B f) where
  le p q := ∃ hle : p.sub ≤ q.sub, ∀ x : p.sub, q.emb ⟨(x : M), hle x.property⟩ = p.emb x
  le_refl p := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans p q r := fun ⟨h1, e1⟩ ⟨h2, e2⟩ ↦
    ⟨h1.trans h2, fun x ↦ (e2 ⟨(x : M), h1 x.property⟩).trans (e1 x)⟩
  le_antisymm p q := fun ⟨h1, e1⟩ ⟨h2, _⟩ ↦ by
    have hsub : p.sub = q.sub := le_antisymm h1 h2
    cases p
    cases q
    dsimp only at hsub e1
    subst hsub
    congr
    ext x
    exact (e1 x).symm

/-- **Fundamental Lemma 1** (van den Dries–Macintyre–Marker 1994, §3):
given ordered-field models `M, N` of
`(realExpansionTheory anStarExpLogFamily).universalConsequences`,
a `logM`-closed `L_an^*`-substructure `B ≤ M`, and an `L_an^*`-embedding `f : B ↪[L_an^*] N`
preserving `logM`, there exist an `L_{an,exp,log}^*`-substructure `E ≤ M` containing `B` and an
`L_{an,exp,log}^*`-embedding `g : E ↪[L_{an,exp,log}^*] N` extending `f`. -/
theorem exists_expClosed_embedding_extension
    (B : (realExpansion anStarFamily).Substructure M)
    (f : B ↪[realExpansion anStarFamily] N)
    (hBlog : ∀ x ∈ B, logM x ∈ B)
    (hflog : ∀ (x : B) (hx : logM (x : M) ∈ B), f ⟨logM (x : M), hx⟩ = logM (f x)) :
    ∃ (E : (realExpansion anStarExpLogFamily).Substructure M)
      (g : E ↪[realExpansion anStarExpLogFamily] N)
      (hBE : (B : Set M) ⊆ (E : Set M)),
      ∀ a : B, g ⟨(a : M), hBE a.property⟩ = f a := by
  have hOrdM : (realExpansion anStarFamily).OrderedStructure M := orderedStructure_anStar_of_expLog
  have hRefM : RealExpansionField anStarFamily M := realExpansionField_anStar_of_expLog (M := M)
  have hOrdN : (realExpansion anStarFamily).OrderedStructure N := orderedStructure_anStar_of_expLog
  have hRefN : RealExpansionField anStarFamily N := realExpansionField_anStar_of_expLog (M := N)
  let p₀ : LogClosedExt M N B f := ⟨B, f, le_rfl, fun _ ↦ rfl, hBlog, hflog⟩
  have hchain : ∀ c : Set (LogClosedExt M N B f), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨p₀, fun _ hp ↦ hp.elim⟩
    · let carrierU : Set M := {x | ∃ p ∈ c, x ∈ p.sub}
      have hcomm : ∀ {n : ℕ} (x : Fin n → M), (∀ i, x i ∈ carrierU) →
          ∃ p ∈ c, ∀ i, x i ∈ p.sub :=
        fun x hx ↦ chain_exists_common_mem hc hne (S := fun p ↦ (p.sub : Set M))
          (fun hle ↦ hle.1) x hx
      let U : L_anStar.Substructure M :=
        { carrier := carrierU
          fun_mem := fun {n} fn x hx ↦ by
            obtain ⟨p, hp, hxp⟩ := hcomm x hx
            exact ⟨p, hp, p.sub.fun_mem fn x hxp⟩ }
      let embFun : U → N := fun x ↦ (x.property.choose).emb ⟨x.val, x.property.choose_spec.2⟩
      have hemb_eq : ∀ (p : LogClosedExt M N B f) (hp : p ∈ c) (x : M) (hx : x ∈ p.sub),
          embFun ⟨x, ⟨p, hp, hx⟩⟩ = p.emb ⟨x, hx⟩ := by
        intro p hp x hx
        dsimp only [embFun]
        let q := (⟨p, hp, hx⟩ : x ∈ U).choose
        have hq : q ∈ c := (⟨p, hp, hx⟩ : x ∈ U).choose_spec.1
        have hxq : x ∈ q.sub := (⟨p, hp, hx⟩ : x ∈ U).choose_spec.2
        rcases hc.total hp hq with hle | hle
        · exact hle.2 ⟨x, hx⟩
        · exact (hle.2 ⟨x, hxq⟩).symm
      let embU : U ↪[L_anStar] N :=
        { toFun := embFun
          inj' := fun x y hxy ↦ by
            obtain ⟨p, hp, h2⟩ := hcomm ![x.val, y.val]
              (fun i ↦ by fin_cases i <;> [exact x.property; exact y.property])
            have hx : x.val ∈ p.sub := h2 0
            have hy : y.val ∈ p.sub := h2 1
            have h1 : embFun x = p.emb ⟨x.val, hx⟩ := hemb_eq p hp x.val hx
            have h2' : embFun y = p.emb ⟨y.val, hy⟩ := hemb_eq p hp y.val hy
            rw [h1, h2'] at hxy
            exact Subtype.ext (congrArg (Subtype.val : p.sub → M) (p.emb.injective hxy))
          map_fun' := fun {n} fn x ↦ by
            obtain ⟨p, hp, hxp⟩ := hcomm (fun i ↦ (x i).val) (fun i ↦ (x i).property)
            have hfun_p : funMap (L := L_anStar) fn (fun i ↦ (x i).val) ∈ p.sub :=
              p.sub.fun_mem fn (fun i ↦ (x i).val) hxp
            have hlhs : embFun (funMap (L := L_anStar) fn x) =
                p.emb ⟨funMap (L := L_anStar) fn (fun i ↦ (x i).val), hfun_p⟩ :=
              hemb_eq p hp _ hfun_p
            have hpmap := p.emb.map_fun fn (fun i ↦ ⟨(x i).val, hxp i⟩)
            have harg : (funMap (L := L_anStar) fn (fun i ↦ (⟨(x i).val, hxp i⟩ : p.sub)) : p.sub) =
                ⟨funMap (L := L_anStar) fn (fun i ↦ (x i).val), hfun_p⟩ := rfl
            rw [harg] at hpmap
            rw [hlhs, hpmap]
            refine congrArg (funMap (L := L_anStar) fn) ?_
            ext i
            exact (hemb_eq p hp (x i).val (hxp i)).symm
          map_rel' := fun {n} r x ↦ by
            obtain ⟨p, hp, hxp⟩ := hcomm (fun i ↦ (x i).val) (fun i ↦ (x i).property)
            have hpmap := p.emb.map_rel r (fun i ↦ ⟨(x i).val, hxp i⟩)
            have harg : (embFun ∘ x) = (⇑p.emb ∘ fun i ↦ ⟨(x i).val, hxp i⟩) := by
              ext i; exact hemb_eq p hp (x i).val (hxp i)
            rw [harg]
            exact hpmap }
      obtain ⟨p₁, hp₁⟩ := hne
      let ub : LogClosedExt M N B f :=
        { sub := U
          emb := embU
          base_le := fun x hx ↦ ⟨p₁, hp₁, p₁.base_le hx⟩
          extends_base :=
              fun a ↦ (hemb_eq p₁ hp₁ a.val (p₁.base_le a.property)).trans (p₁.extends_base a)
          log_closed := fun x ⟨p, hp, hxp⟩ ↦ ⟨p, hp, p.log_closed x hxp⟩
          map_log := fun x hx ↦ by
            obtain ⟨p, hp, hxp⟩ := x.property
            have hlogp : logM x.val ∈ p.sub := p.log_closed x.val hxp
            change embFun ⟨logM x.val, hx⟩ = logM (embFun x)
            rw [hemb_eq p hp (logM x.val) hlogp, p.map_log ⟨x.val, hxp⟩ hlogp,
              hemb_eq p hp x.val hxp] }
      exact ⟨ub, fun p hp ↦ ⟨fun x hx ↦ ⟨p, hp, hx⟩, fun x ↦ hemb_eq p hp x.val x.property⟩⟩
  obtain ⟨m, hm_max⟩ := zorn_le hchain
  have hm_exp : ∀ a ∈ m.sub, expM a ∈ m.sub := by
    intro a ha
    by_contra hnot
    obtain ⟨D₁, h₁, hle, hexp, hext, hlog₁, hmlog₁⟩ :=
      exists_expStep_extension m.sub m.emb m.log_closed m.map_log ha hnot
    let m₁ : LogClosedExt M N B f :=
      { sub := D₁
        emb := h₁
        base_le := m.base_le.trans hle
        extends_base := fun x ↦ (hext ⟨x.val, m.base_le x.property⟩).trans (m.extends_base x)
        log_closed := hlog₁
        map_log := hmlog₁ }
    have hm_le : m ≤ m₁ := ⟨hle, hext⟩
    have hm₁_le : m₁ ≤ m := hm_max hm_le
    exact hnot (hm₁_le.1 hexp)
  have hm_map_exp : ∀ (a : m.sub) (ha : expM (a : M) ∈ m.sub),
      m.emb ⟨expM (a : M), ha⟩ = expM (m.emb a) := fun a ha ↦ by
    have hpos : 0 < m.emb ⟨expM (a : M), ha⟩ := by
      rw [← embedding_map_zero m.emb, embedding_lt_iff m.emb]
      exact expM_pos (a : M)
    have hlog_eq : logM (m.emb ⟨expM (a : M), ha⟩) = m.emb a := by
      have h1 := m.map_log ⟨expM (a : M), ha⟩ (by rw [logM_expM]; exact a.property)
      rw [← h1]
      exact congrArg m.emb (Subtype.ext (logM_expM (a : M)))
    rw [← expM_logM hpos, hlog_eq]
  let E : L_expLog.Substructure M :=
    { carrier := (m.sub : Set M)
      fun_mem := fun {n} fn x hx ↦ by
        cases fn with
        | constSym r =>
          have hmap := anStarToExpLog.map_onFunction (M := M)
            (RealExpansionFunc.constSym r : L_anStar.Functions 0) x
          rw [anStarToExpLog_onFunction_constSym] at hmap
          rw [hmap]
          exact m.sub.fun_mem (RealExpansionFunc.constSym r : L_anStar.Functions 0) x hx
        | addSym =>
          have hmap := anStarToExpLog.map_onFunction (M := M)
            (RealExpansionFunc.addSym : L_anStar.Functions 2) x
          rw [anStarToExpLog_onFunction_addSym] at hmap
          rw [hmap]
          exact m.sub.fun_mem (RealExpansionFunc.addSym : L_anStar.Functions 2) x hx
        | mulSym =>
          have hmap := anStarToExpLog.map_onFunction (M := M)
            (RealExpansionFunc.mulSym : L_anStar.Functions 2) x
          rw [anStarToExpLog_onFunction_mulSym] at hmap
          rw [hmap]
          exact m.sub.fun_mem (RealExpansionFunc.mulSym : L_anStar.Functions 2) x hx
        | familySym fn' hfn' =>
          rcases hfn' with h_an | h_exp | h_log
          · have hmap := anStarToExpLog.map_onFunction (M := M)
              (RealExpansionFunc.familySym fn' h_an : L_anStar.Functions n) x
            rw [anStarToExpLog_onFunction_familySym] at hmap
            rw [hmap]
            exact m.sub.fun_mem (RealExpansionFunc.familySym fn' h_an : L_anStar.Functions n) x hx
          · rcases n with _ | _ | n
            · exact h_exp.elim
            · obtain rfl : fn' = expUnaryFun := h_exp
              have harg : x = ![x 0] := by ext i; fin_cases i; rfl
              change funMap (L := L_expLog)
                (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
                  L_expLog.Functions 1) x ∈ m.sub
              rw [harg, ← expM_def]
              exact hm_exp (x 0) (hx 0)
            · exact h_exp.elim
          · rcases n with _ | _ | n
            · exact h_log.elim
            · obtain rfl : fn' = logUnaryFun := h_log
              have harg : x = ![x 0] := by ext i; fin_cases i; rfl
              change funMap (L := L_expLog)
                (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
                  L_expLog.Functions 1) x ∈ m.sub
              rw [harg, ← logM_def]
              exact m.log_closed (x 0) (hx 0)
            · exact h_log.elim }
  let g : E ↪[L_expLog] N :=
    { toFun := fun x ↦ m.emb ⟨x.val, x.property⟩
      inj' := fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : m.sub → M) (m.emb.injective hxy))
      map_fun' := fun {n} fn x ↦ by
        cases fn with
        | constSym r =>
          have h := m.emb.map_fun (RealExpansionFunc.constSym r : L_anStar.Functions 0)
            (fun i ↦ ⟨(x i).val, (x i).property⟩)
          have hN := anStarToExpLog.map_onFunction (M := N)
            (RealExpansionFunc.constSym r : L_anStar.Functions 0)
            (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
          have hM := anStarToExpLog.map_onFunction (M := M)
            (RealExpansionFunc.constSym r : L_anStar.Functions 0) (fun i ↦ (x i).val)
          rw [anStarToExpLog_onFunction_constSym] at hN hM
          change m.emb ⟨funMap (L := L_expLog)
              (RealExpansionFunc.constSym r : L_expLog.Functions 0) (fun i ↦ (x i).val), _⟩ =
            funMap (L := L_expLog) (RealExpansionFunc.constSym r : L_expLog.Functions 0)
              (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
          rw [hN, ← h]
          exact congrArg m.emb (Subtype.ext hM)
        | addSym =>
          have h := m.emb.map_fun (RealExpansionFunc.addSym : L_anStar.Functions 2)
            (fun i ↦ ⟨(x i).val, (x i).property⟩)
          have hN := anStarToExpLog.map_onFunction (M := N)
            (RealExpansionFunc.addSym : L_anStar.Functions 2)
            (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
          have hM := anStarToExpLog.map_onFunction (M := M)
            (RealExpansionFunc.addSym : L_anStar.Functions 2) (fun i ↦ (x i).val)
          rw [anStarToExpLog_onFunction_addSym] at hN hM
          change m.emb ⟨funMap (L := L_expLog)
              (RealExpansionFunc.addSym : L_expLog.Functions 2) (fun i ↦ (x i).val), _⟩ =
            funMap (L := L_expLog) (RealExpansionFunc.addSym : L_expLog.Functions 2)
              (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
          rw [hN, ← h]
          exact congrArg m.emb (Subtype.ext hM)
        | mulSym =>
          have h := m.emb.map_fun (RealExpansionFunc.mulSym : L_anStar.Functions 2)
            (fun i ↦ ⟨(x i).val, (x i).property⟩)
          have hN := anStarToExpLog.map_onFunction (M := N)
            (RealExpansionFunc.mulSym : L_anStar.Functions 2)
            (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
          have hM := anStarToExpLog.map_onFunction (M := M)
            (RealExpansionFunc.mulSym : L_anStar.Functions 2) (fun i ↦ (x i).val)
          rw [anStarToExpLog_onFunction_mulSym] at hN hM
          change m.emb ⟨funMap (L := L_expLog)
              (RealExpansionFunc.mulSym : L_expLog.Functions 2) (fun i ↦ (x i).val), _⟩ =
            funMap (L := L_expLog) (RealExpansionFunc.mulSym : L_expLog.Functions 2)
              (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
          rw [hN, ← h]
          exact congrArg m.emb (Subtype.ext hM)
        | familySym fn' hfn' =>
          rcases hfn' with h_an | h_exp | h_log
          · have h := m.emb.map_fun (RealExpansionFunc.familySym fn' h_an : L_anStar.Functions n)
              (fun i ↦ ⟨(x i).val, (x i).property⟩)
            have hN := anStarToExpLog.map_onFunction (M := N)
              (RealExpansionFunc.familySym fn' h_an : L_anStar.Functions n)
              (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
            have hM := anStarToExpLog.map_onFunction (M := M)
              (RealExpansionFunc.familySym fn' h_an : L_anStar.Functions n) (fun i ↦ (x i).val)
            rw [anStarToExpLog_onFunction_familySym] at hN hM
            change m.emb ⟨funMap (L := L_expLog)
                (RealExpansionFunc.familySym fn' (anStarFamily_subset_anStarExpLogFamily n h_an) :
                  L_expLog.Functions n) (fun i ↦ (x i).val), _⟩ =
              funMap (L := L_expLog)
                (RealExpansionFunc.familySym fn' (anStarFamily_subset_anStarExpLogFamily n h_an) :
                  L_expLog.Functions n) (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
            rw [hN, ← h]
            exact congrArg m.emb (Subtype.ext hM)
          · rcases n with _ | _ | n
            · exact h_exp.elim
            · obtain rfl : fn' = expUnaryFun := h_exp
              have hargM : (fun i : Fin 1 ↦ (x i).val) = ![(x 0).val] := by ext i; fin_cases i; rfl
              have hargN : (⇑m.emb ∘ fun i : Fin 1 ↦ (⟨(x i).val, (x i).property⟩ : m.sub)) =
                  ![m.emb ⟨(x 0).val, (x 0).property⟩] := by ext i; fin_cases i; rfl
              change m.emb ⟨funMap (L := L_expLog)
                  (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
                    L_expLog.Functions 1) (fun i ↦ (x i).val), _⟩ =
                funMap (L := L_expLog)
                  (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
                    L_expLog.Functions 1) (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
              rw [hargN, ← expM_def, ← hm_map_exp ⟨(x 0).val, (x 0).property⟩ (hm_exp (x 0).val
                  (x 0).property)]
              have hval : funMap (L := L_expLog)
                  (RealExpansionFunc.familySym expUnaryFun anStarExpLogFamily_exp_mem :
                    L_expLog.Functions 1) (fun i ↦ (x i).val) = expM (x 0).val := by
                rw [hargM, ← expM_def]
              exact congrArg m.emb (Subtype.ext hval)
            · exact h_exp.elim
          · rcases n with _ | _ | n
            · exact h_log.elim
            · obtain rfl : fn' = logUnaryFun := h_log
              have hargM : (fun i : Fin 1 ↦ (x i).val) = ![(x 0).val] := by ext i; fin_cases i; rfl
              have hargN : (⇑m.emb ∘ fun i : Fin 1 ↦ (⟨(x i).val, (x i).property⟩ : m.sub)) =
                  ![m.emb ⟨(x 0).val, (x 0).property⟩] := by ext i; fin_cases i; rfl
              change m.emb ⟨funMap (L := L_expLog)
                  (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
                    L_expLog.Functions 1) (fun i ↦ (x i).val), _⟩ =
                funMap (L := L_expLog)
                  (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
                    L_expLog.Functions 1) (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩)
              rw [hargN, ← logM_def, ← m.map_log ⟨(x 0).val, (x 0).property⟩ (m.log_closed
                  (x 0).val (x 0).property)]
              have hval : funMap (L := L_expLog)
                  (RealExpansionFunc.familySym logUnaryFun anStarExpLogFamily_log_mem :
                    L_expLog.Functions 1) (fun i ↦ (x i).val) = logM (x 0).val := by
                rw [hargM, ← logM_def]
              exact congrArg m.emb (Subtype.ext hval)
            · exact h_log.elim
      map_rel' := fun {n} r x ↦ by
        cases r
        have h := m.emb.map_rel (RealExpansionRel.leSym : L_anStar.Relations 2)
          (fun i ↦ ⟨(x i).val, (x i).property⟩)
        have hN := anStarToExpLog.map_onRelation (M := N)
          (RealExpansionRel.leSym : L_anStar.Relations 2) (⇑m.emb ∘ fun i ↦ ⟨(x i).val,
              (x i).property⟩)
        have hM := anStarToExpLog.map_onRelation (M := M)
          (RealExpansionRel.leSym : L_anStar.Relations 2) (fun i ↦ (x i).val)
        rw [anStarToExpLog_onRelation_leSym] at hN hM
        change RelMap (L := L_expLog) (RealExpansionRel.leSym : L_expLog.Relations 2)
            (⇑m.emb ∘ fun i ↦ ⟨(x i).val, (x i).property⟩) ↔
          RelMap (L := L_expLog) (RealExpansionRel.leSym : L_expLog.Relations 2) (fun i ↦ (x i).val)
        rw [hN, hM]
        exact h }
  exact ⟨E, g, m.base_le, m.extends_base⟩

end FundamentalLemma1

end Real
