module
public import PaperLib.Probability.RandomMatrixUniversality.ResolventMinor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # EKYY `2p`-th Moment Fluctuation Averaging (sharp off-diagonal/Schur form). -/
public section
noncomputable section
open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal
namespace ProbabilityTheory
private inductive ResAtom (N : ℕ) where
  | entry (T : Finset (Fin N)) (a b : Fin N)
  | invDiag (T : Finset (Fin N)) (a : Fin N)
private structure ResTerm (N : ℕ) where
  sgn : ℂ
  atoms : List (ResAtom N)
private def ResAtom.eval {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : ResAtom N → ℂ
  | .entry T a b => twMinorRes₁ A T z a b | .invDiag T a => (twMinorRes₁ A T z a a)⁻¹
private def ResAtom.isOffDiag {N : ℕ} : ResAtom N → ℕ
  | .entry _ a b => if a = b then 0 else 1 | .invDiag _ _ => 0
private def ResAtom.indepOf {N : ℕ} (r : Fin N) : ResAtom N → Prop
  | .entry T _ _ => r ∈ T | .invDiag T _ => r ∈ T
private def ResAtom.activeAt {N : ℕ} (r : Fin N) : ResAtom N → Prop
  | .entry T a b => r ∉ T ∧ (a = r ∨ b = r) | .invDiag T a => r ∉ T ∧ a = r
private def ResAtom.valid {N : ℕ} : ResAtom N → Prop
  | .entry T a b => a ∉ T ∧ b ∉ T | .invDiag T a => a ∉ T
private def ResAtom.subset {N : ℕ} (S : Finset (Fin N)) : ResAtom N → Prop
  | .entry T _ _ => T ⊆ S | .invDiag T _ => T ⊆ S
private def ResTerm.eval {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (t : ResTerm N) : ℂ :=
  t.sgn * (t.atoms.map (ResAtom.eval A z)).prod
private def ResTerm.offDiag {N : ℕ} (t : ResTerm N) : ℕ := (t.atoms.map ResAtom.isOffDiag).sum
private def ResTerm.allIndep {N : ℕ} (r : Fin N) (t : ResTerm N) : Prop :=
  ∀ f ∈ t.atoms, f.indepOf r
private def ResTerm.hasActive {N : ℕ} (r : Fin N) (t : ResTerm N) : Prop :=
  ∃ f ∈ t.atoms, f.activeAt r
private def ResTerm.valid {N : ℕ} (t : ResTerm N) : Prop :=
  (t.sgn = 1 ∨ t.sgn = -1) ∧ ∀ f ∈ t.atoms, f.valid
private def ResTerm.subset {N : ℕ} (S : Finset (Fin N)) (t : ResTerm N) : Prop :=
  ∀ f ∈ t.atoms, f.subset S
private def minorDiagApprox {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (M : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ) (i : Fin N) : ℂ :=
  (-z - ∑ k ∈ Finset.univ \ insert i T, (S i k : ℂ) * twMinorRes₁ M (insert i T) z k k)⁻¹
private lemma measurable_minorDiagApprox {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Fin N)) (z : ℂ) (i : Fin N) :
    Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ minorDiagApprox S M T z i) :=
  (measurable_const.sub (Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_minorResolvent_apply (insert i T) z k k))).inv
private lemma minorDiagApprox_eq_of_zeroRowsCols_eq {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    {r i : Fin N} {T : Finset (Fin N)} (hr : r ∈ insert i T) {A A' : Matrix (Fin N) (Fin N) ℂ}
    (h : zeroRowsCols A {r} = zeroRowsCols A' {r}) (z : ℂ) :
    minorDiagApprox S A T z i = minorDiagApprox S A' T z i := by
  dsimp only [minorDiagApprox]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [minorResolvent_eq_of_zeroRowsCols_eq hr h z]
private lemma norm_minorDiagApprox_le {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS_nn : ∀ a b, 0 ≤ S a b) {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset (Fin N)) (i : Fin N) : ‖minorDiagApprox S M T z i‖ ≤ z.im⁻¹ := by
  set U := Finset.univ \ insert i T
  set d := -z - ∑ k ∈ U, (S i k : ℂ) * twMinorRes₁ M (insert i T) z k k
  have hsum_nn : 0 ≤ ∑ k ∈ U, S i k * (twMinorRes₁ M (insert i T) z k k).im :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hS_nn i k) (by
      rw [minorResolvent_def]
      exact ((isHermitian_zeroRowsCols hM (insert i T)).im_inv_sub_smul_one_apply_self_pos hz k).le)
  have hdim : d.im = -z.im - ∑ k ∈ U, S i k * (twMinorRes₁ M (insert i T) z k k).im := by
    simp only [d, sub_im, neg_im, Complex.im_sum, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  simpa [minorDiagApprox, U, d, norm_inv] using inv_anti₀ hz
    ((by linarith [neg_le_abs d.im] : z.im ≤ |d.im|).trans (Complex.abs_im_le_norm d))
private def ResTerm.evalCentered {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (t : ResTerm N) : ℂ :=
  if t.offDiag = 0 then
    match t.atoms with
    | [f] => match f with | .entry T i _ => t.eval A z - minorDiagApprox S A T z i | _ => t.eval A z
    | _ => t.eval A z
  else t.eval A z
private instance instDecActive {N : ℕ} (r : Fin N) (f : ResAtom N) : Decidable (f.activeAt r) := by
  cases f <;> dsimp only [ResAtom.activeAt] <;> exact inferInstance
private instance instDecHasAct {N : ℕ} (r : Fin N) (t : ResTerm N) : Decidable (t.hasActive r) :=
  inferInstanceAs (Decidable (∃ f ∈ t.atoms, f.activeAt r))
private lemma ResAtom.subset_trans {N : ℕ} {S₁ S₂ : Finset (Fin N)} {f : ResAtom N}
    (h : f.subset S₁) (hS : S₁ ⊆ S₂) : f.subset S₂ := by cases f <;> exact h.trans hS
private lemma ResAtom.measurable_eval {N : ℕ} (z : ℂ) (f : ResAtom N) :
    Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ f.eval M z) := by
  cases f with
  | entry T a b => exact measurable_minorResolvent_apply T z a b
  | invDiag T a => exact (measurable_minorResolvent_apply T z a a).inv
private lemma ResTerm.measurable_eval {N : ℕ} (z : ℂ) (t : ResTerm N) :
    Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ t.eval M z) := by
  suffices h : ∀ L : List (ResAtom N),
      Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (L.map (ResAtom.eval M z)).prod) from
    measurable_const.mul (h t.atoms)
  intro L; induction L with
  | nil => exact measurable_const
  | cons f fs ih => simp only [List.map_cons, List.prod_cons]; exact (f.measurable_eval z).mul ih
private lemma ResTerm.measurable_evalCentered {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (z : ℂ)
    (t : ResTerm N) : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ t.evalCentered S M z) := by
  dsimp only [ResTerm.evalCentered]; split_ifs
  · rcases t with ⟨sgn, atoms⟩; rcases atoms with _ | ⟨a, _ | ⟨b, l⟩⟩ <;>
      first | exact ResTerm.measurable_eval z _ | cases a with
      | entry T i _ => exact (ResTerm.measurable_eval z _).sub (measurable_minorDiagApprox S T z i)
      | invDiag _ _ => exact ResTerm.measurable_eval z _
  · exact t.measurable_eval z
private lemma ResTerm.eval_eq_of_allIndep {N : ℕ} {r : Fin N} {t : ResTerm N}
    (ht : t.allIndep r) {A A' : Matrix (Fin N) (Fin N) ℂ}
    (h : zeroRowsCols A {r} = zeroRowsCols A' {r}) (z : ℂ) : t.eval A z = t.eval A' z := by
  dsimp only [ResTerm.eval]; congr 1
  suffices ∀ L : List (ResAtom N), (∀ f ∈ L, f.indepOf r) →
      L.map (ResAtom.eval A z) = L.map (ResAtom.eval A' z) from congr_arg List.prod (this _ ht)
  intro L hL; refine List.map_congr_left fun f hf ↦ ?_
  cases f <;> (dsimp only [ResAtom.eval]; rw [minorResolvent_eq_of_zeroRowsCols_eq (hL _ hf) h z])
private lemma ResTerm.evalCentered_eq_of_allIndep {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    {r : Fin N} {t : ResTerm N} (ht : t.allIndep r) {A A' : Matrix (Fin N) (Fin N) ℂ}
    (h : zeroRowsCols A {r} = zeroRowsCols A' {r}) (z : ℂ) :
    t.evalCentered S A z = t.evalCentered S A' z := by
  have hev := t.eval_eq_of_allIndep ht h z
  rcases t with ⟨sgn, atoms⟩; dsimp only [ResTerm.evalCentered] at hev ⊢; split_ifs
  · rcases atoms with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> first | exact hev | cases a with
      | entry T i j => dsimp only; rw [hev, minorDiagApprox_eq_of_zeroRowsCols_eq S
          (Finset.mem_insert_of_mem (ht (.entry T i j) (by simp))) h z]
      | invDiag _ _ => exact hev
  · exact hev
private def ResAtom.mainAt {N : ℕ} (r : Fin N) : ResAtom N → ResAtom N
  | .entry T a b => if r ∈ T ∨ a = r ∨ b = r then .entry T a b else .entry (insert r T) a b
  | .invDiag T a => if r ∈ T ∨ a = r then .invDiag T a else .invDiag (insert r T) a
private def ResAtom.remAt {N : ℕ} (r : Fin N) : ResAtom N → Option (ℂ × List (ResAtom N))
  | .entry T a b => if r ∈ T ∨ a = r ∨ b = r then none
      else some (1, [.entry T a r, .entry T r b, .invDiag T r])
  | .invDiag T a => if r ∈ T ∨ a = r then none
      else some (-1, [.entry T a r, .entry T r a, .invDiag T a, .invDiag (insert r T) a,
        .invDiag T r])
private lemma ResAtom.expand_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (r : Fin N) (f : ResAtom N) :
    f.eval A z = (f.mainAt r).eval A z + match f.remAt r with
      | none => 0 | some (s, L) => s * (L.map (ResAtom.eval A z)).prod := by
  cases f with
  | entry T a b =>
      dsimp only [ResAtom.mainAt, ResAtom.remAt]; split_ifs with h
      · simp
      · push Not at h; simp only [ResAtom.eval, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, one_mul]
        rw [minorResolvent_schur_expand hA hz T r a b h.2.1 h.2.2, div_eq_mul_inv, mul_assoc]
  | invDiag T a =>
      dsimp only [ResAtom.mainAt, ResAtom.remAt]; split_ifs with h
      · simp
      · push Not at h; simp only [ResAtom.eval, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        nth_rw 1 [minorResolvent_inv_self_expand hA hz T r a h.2]; ring
private def expandAtomsAt {N : ℕ} (r : Fin N) (sgn : ℂ) (pref : List (ResAtom N)) :
    List (ResAtom N) → List (ResTerm N)
  | [] => [{ sgn := sgn, atoms := pref }]
  | f :: fs =>
      let rest := expandAtomsAt r sgn (pref ++ [f.mainAt r]) fs
      match f.remAt r with
      | none => rest
      | some (s, L) => { sgn := sgn * s, atoms := pref ++ L ++ fs } :: rest
private lemma eval_expandAtomsAt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (r : Fin N) (sgn : ℂ) (pref suf : List (ResAtom N)) :
    sgn * ((pref ++ suf).map (ResAtom.eval A z)).prod =
      ((expandAtomsAt r sgn pref suf).map (ResTerm.eval A z)).sum := by
  induction suf generalizing pref with
  | nil => simp [expandAtomsAt, ResTerm.eval]
  | cons f fs ih =>
      dsimp only [expandAtomsAt]; have h1 := ih (pref ++ [f.mainAt r])
      rw [show ((pref ++ [f.mainAt r]) ++ fs) = pref ++ (f.mainAt r :: fs) by simp] at h1
      have hsplit := f.expand_eq hA hz r; cases hrem : f.remAt r with
      | none => rw [hrem, add_zero] at hsplit; rw [← h1]; simp [List.map_append, hsplit]
      | some p =>
          rcases p with ⟨s, L⟩; rw [hrem] at hsplit
          simp only [List.map_cons, List.sum_cons, ResTerm.eval, ← h1, List.map_append,
            List.prod_append, List.map_cons, List.prod_cons, hsplit]; ring
private def expandTermAt {N : ℕ} (K : ℕ) (r : Fin N) (t : ResTerm N) : List (ResTerm N) :=
  if K ≤ t.offDiag then [t] else expandAtomsAt r t.sgn [] t.atoms
private def expandOverList {N : ℕ} (K : ℕ) : List (Fin N) → List (ResTerm N) → List (ResTerm N)
  | [], ts => ts
  | r :: rs, ts => expandOverList K rs (ts.flatMap (expandTermAt K r))
private lemma sum_eval_expandTermAt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (K : ℕ) (r : Fin N) (t : ResTerm N) :
    ((expandTermAt K r t).map (ResTerm.eval A z)).sum = t.eval A z := by
  dsimp only [expandTermAt]; split_ifs
  · simp
  · rw [← eval_expandAtomsAt hA hz r t.sgn [] t.atoms]; rfl
private lemma sum_eval_expandOverList {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (K : ℕ) (rs : List (Fin N)) (ts : List (ResTerm N)) :
    ((expandOverList K rs ts).map (ResTerm.eval A z)).sum = (ts.map (ResTerm.eval A z)).sum := by
  induction rs generalizing ts with
  | nil => rfl
  | cons r rs ih =>
      dsimp only [expandOverList]; rw [ih]; induction ts with
      | nil => simp
      | cons t ts iht => simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, sum_eval_expandTermAt hA hz K r t, iht]
/-- Invariants preserved by `expandAtomsAt`. -/
private lemma expandAtomsAt_invariants {N : ℕ} (r : Fin N) (S : Finset (Fin N)) (sgn : ℂ)
    (hsgn : sgn = 1 ∨ sgn = -1) (pref suf : List (ResAtom N))
    (hpref_v : ∀ f ∈ pref, f.valid) (hsuf_v : ∀ f ∈ suf, f.valid)
    (hpref_s : ∀ f ∈ pref, f.subset (insert r S)) (hsuf_s : ∀ f ∈ suf, f.subset S)
    (hpref_r : ∀ f ∈ pref, f.indepOf r ∨ f.activeAt r)
    (u : ResTerm N) (hu : u ∈ expandAtomsAt r sgn pref suf) :
    u.valid ∧ u.subset (insert r S) ∧
      u.atoms.length ≤ pref.length + suf.length + 4 ∧
      (∀ q : Fin N, (∀ f ∈ pref ++ suf, f.indepOf q) → u.allIndep q) ∧
      (∀ q : Fin N, q ≠ r → (∃ f ∈ pref ++ suf, f.activeAt q) → u.hasActive q) ∧
      (u.allIndep r ∨ u.hasActive r) ∧
      (u.atoms = pref ++ suf.map (ResAtom.mainAt r) ∧ u.sgn = sgn ∧
          u.offDiag = ((pref ++ suf).map ResAtom.isOffDiag).sum ∨
        ((pref ++ suf).map ResAtom.isOffDiag).sum + 1 ≤ u.offDiag ∧
          (∀ q : Fin N, q ≠ r → u.hasActive q → ∃ f ∈ pref ++ suf, f.activeAt q) ∧
          (((pref ++ suf).map ResAtom.isOffDiag).sum = 0 → 2 ≤ u.offDiag)) := by
  induction suf generalizing pref with
  | nil =>
      simp only [expandAtomsAt, List.mem_singleton] at hu; subst hu
      refine ⟨⟨hsgn, hpref_v⟩, hpref_s, by simp, fun q hq ↦ by simpa [ResTerm.allIndep] using hq,
        fun q _ hq ↦ by simpa [ResTerm.hasActive] using hq,
        (em (∃ f ∈ pref, f.activeAt r)).elim Or.inr fun hact ↦ Or.inl fun f hf ↦
          (hpref_r f hf).resolve_right (by push Not at hact; exact hact f hf),
        Or.inl ⟨by simp, rfl, by simp [ResTerm.offDiag]⟩⟩
  | cons f fs ih =>
      dsimp only [expandAtomsAt] at hu
      have hf_v := hsuf_v f List.mem_cons_self; have hf_s := hsuf_s f List.mem_cons_self
      have hfs_v : ∀ g ∈ fs, g.valid := fun g hg ↦ hsuf_v g (List.mem_cons_of_mem _ hg)
      have hfs_s : ∀ g ∈ fs, g.subset S := fun g hg ↦ hsuf_s g (List.mem_cons_of_mem _ hg)
      have hfm_v : (f.mainAt r).valid := by
        cases f with
        | entry T a b =>
            dsimp only [ResAtom.mainAt]; split_ifs with h
            · exact hf_v
            · push Not at h; exact ⟨by simp [hf_v.1, h.2.1], by simp [hf_v.2, h.2.2]⟩
        | invDiag T a =>
            dsimp only [ResAtom.mainAt]; split_ifs with h
            · exact hf_v
            · push Not at h; simpa [ResAtom.valid, h.2] using hf_v
      have hfm_s : (f.mainAt r).subset (insert r S) := by
        cases f <;> (dsimp only [ResAtom.mainAt]; split_ifs <;>
          [exact hf_s.trans (Finset.subset_insert r S); exact Finset.insert_subset_insert r hf_s])
      have hfm_r : (f.mainAt r).indepOf r ∨ (f.mainAt r).activeAt r := by
        cases f <;> (dsimp only [ResAtom.mainAt]; split_ifs with h <;>
          [exact h.elim Or.inl fun h2 ↦ (em (r ∈ _)).elim Or.inl fun hT ↦ Or.inr ⟨hT, h2⟩;
           exact Or.inl (Finset.mem_insert_self r _)])
      have hfm_off : (f.mainAt r).isOffDiag = f.isOffDiag := by
        cases f <;> dsimp only [ResAtom.mainAt] <;> split_ifs <;> rfl
      have hfm_ind (q : Fin N) : f.indepOf q → (f.mainAt r).indepOf q := by
        cases f <;> (dsimp only [ResAtom.mainAt]; split_ifs <;>
          [exact id; exact fun hq ↦ Finset.mem_insert_of_mem hq])
      have hfm_act (q : Fin N) (hqr : q ≠ r) : f.activeAt q ↔ (f.mainAt r).activeAt q := by
        cases f <;> (dsimp only [ResAtom.mainAt]; split_ifs <;> [rfl; simp [ResAtom.activeAt, hqr]])
      by_cases hu_rest : u ∈ expandAtomsAt r sgn (pref ++ [f.mainAt r]) fs
      · obtain ⟨hv, hs, hlen, hind, hact, hr_or, hbranch⟩ := ih (pref ++ [f.mainAt r])
          (fun g hg ↦ (List.mem_append.mp hg).elim (hpref_v g) fun h1 ↦ by
            simp only [List.mem_singleton] at h1; exact h1 ▸ hfm_v) hfs_v
          (fun g hg ↦ (List.mem_append.mp hg).elim (hpref_s g) fun h1 ↦ by
            simp only [List.mem_singleton] at h1; exact h1 ▸ hfm_s) hfs_s
          (fun g hg ↦ (List.mem_append.mp hg).elim (hpref_r g) fun h1 ↦ by
            simp only [List.mem_singleton] at h1; exact h1 ▸ hfm_r) hu_rest
        have hoff_eq : (((pref ++ [f.mainAt r]) ++ fs).map ResAtom.isOffDiag).sum =
            ((pref ++ f :: fs).map ResAtom.isOffDiag).sum := by
          simp [List.map_append, List.sum_append, hfm_off]
        refine ⟨hv, hs, by simp [List.length_append] at hlen ⊢; omega,
          fun q hq ↦ hind q fun g hg ↦ by
            simp only [List.mem_append, List.mem_singleton] at hg
            rcases hg with (hg | rfl) | hg
            · exact hq g (List.mem_append_left _ hg)
            · exact hfm_ind q (hq f (List.mem_append_right _ List.mem_cons_self))
            · exact hq g (List.mem_append_right _ (List.mem_cons_of_mem _ hg)),
          fun q hqr ⟨g, hg, hga⟩ ↦ hact q hqr (by
            simp only [List.mem_append, List.mem_cons] at hg
            rcases hg with hg | rfl | hg
            · exact ⟨g, by simp [hg], hga⟩
            · exact ⟨g.mainAt r, by simp, (hfm_act q hqr).mp hga⟩
            · exact ⟨g, by simp [hg], hga⟩),
          hr_or, hbranch.elim (fun ⟨hat, hsgn_u, hoff⟩ ↦
            Or.inl ⟨by simpa [List.append_assoc] using hat, hsgn_u, hoff_eq ▸ hoff⟩)
            fun ⟨hoff, hback, hz2⟩ ↦ Or.inr ⟨hoff_eq ▸ hoff, fun q hqr hq ↦ by
              obtain ⟨g, hg, hga⟩ := hback q hqr hq
              simp only [List.mem_append, List.mem_singleton] at hg
              rcases hg with (hg | rfl) | hg <;>
                first | exact ⟨g, by simp [hg], hga⟩ | exact ⟨f, by simp, (hfm_act q hqr).mpr hga⟩,
              fun h0 ↦ hz2 (hoff_eq.trans h0)⟩⟩
      · cases hrem : f.remAt r with
        | none => rw [hrem] at hu; exact absurd hu hu_rest
        | some p =>
            rcases p with ⟨s, L⟩; rw [hrem] at hu
            rcases List.mem_cons.mp hu with rfl | h'
            · cases f with
              | entry T a b =>
                  dsimp only [ResAtom.remAt] at hrem; split_ifs at hrem with h; push Not at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrem; obtain ⟨rfl, rfl⟩ := hrem
                  refine ⟨⟨by rcases hsgn with rfl | rfl <;> simp, fun g hg ↦ by
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with (hg | rfl | rfl | rfl) | hg
                    · exact hpref_v g hg
                    · exact ⟨hf_v.1, h.1⟩
                    · exact ⟨h.1, hf_v.2⟩
                    · exact h.1
                    · exact hfs_v g hg⟩, fun g hg ↦ by
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with (hg | rfl | rfl | rfl) | hg <;>
                      first | exact hpref_s g hg | exact hf_s.trans (Finset.subset_insert r S) |
                        exact ResAtom.subset_trans (hfs_s g hg) (Finset.subset_insert r S),
                    by simp [List.length_append]; omega, fun q hq g hg ↦ by
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with (hg | rfl | rfl | rfl) | hg <;>
                        first | exact hq g (by simp [hg]) | exact hq (.entry T a b) (by simp),
                    fun q hqr ⟨g, hg, hga⟩ ↦ by
                      simp only [List.mem_append, List.mem_cons] at hg
                      rcases hg with hg | rfl | hg
                      · exact ⟨g, by simp [hg], hga⟩
                      · exact hga.2.elim (fun he ↦ ⟨.entry T a r, by simp, hga.1, Or.inl he⟩)
                          fun he ↦ ⟨.entry T r b, by simp, hga.1, Or.inr he⟩
                      · exact ⟨g, by simp [hg], hga⟩,
                    Or.inr ⟨.entry T a r, by simp, h.1, Or.inr rfl⟩,
                    Or.inr ⟨?_, fun q hqr ⟨g, hg, hga⟩ ↦ by
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with (hg | rfl | rfl | rfl) | hg
                      · exact ⟨g, by simp [hg], hga⟩
                      · exact ⟨.entry T a b, by simp, hga.1, Or.inl (hga.2.resolve_right hqr.symm)⟩
                      · exact ⟨.entry T a b, by simp, hga.1, Or.inr (hga.2.resolve_left hqr.symm)⟩
                      · exact absurd hga.2 hqr.symm
                      · exact ⟨g, by simp [hg], hga⟩, ?_⟩⟩
                  · simp only [ResTerm.offDiag, List.map_append, List.sum_append, List.map_cons,
                      List.sum_cons, List.map_nil, List.sum_nil, ResAtom.isOffDiag,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2.1,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2.2.symm]; split_ifs <;> omega
                  · intro _; simp only [ResTerm.offDiag, List.map_append, List.sum_append,
                      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, ResAtom.isOffDiag,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2.1,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2.2.symm]; omega
              | invDiag T a =>
                  dsimp only [ResAtom.remAt] at hrem; split_ifs at hrem with h; push Not at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrem; obtain ⟨rfl, rfl⟩ := hrem
                  refine ⟨⟨by rcases hsgn with rfl | rfl <;> simp, fun g hg ↦ by
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with (hg | rfl | rfl | rfl | rfl | rfl) | hg
                    · exact hpref_v g hg
                    · exact ⟨hf_v, h.1⟩
                    · exact ⟨h.1, hf_v⟩
                    · exact hf_v
                    · simpa [ResAtom.valid, h.2] using hf_v
                    · exact h.1
                    · exact hfs_v g hg⟩, fun g hg ↦ by
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with (hg | rfl | rfl | rfl | rfl | rfl) | hg <;>
                      first | exact hpref_s g hg | exact hf_s.trans (Finset.subset_insert r S) |
                        exact Finset.insert_subset_insert r hf_s |
                        exact ResAtom.subset_trans (hfs_s g hg) (Finset.subset_insert r S),
                    by simp [List.length_append]; omega, fun q hq g hg ↦ by
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with (hg | rfl | rfl | rfl | rfl | rfl) | hg <;>
                        first | exact hq g (by simp [hg]) | exact hq (.invDiag T a) (by simp) |
                          exact Finset.mem_insert_of_mem (hq (.invDiag T a) (by simp)),
                    fun q hqr ⟨g, hg, hga⟩ ↦ by
                      simp only [List.mem_append, List.mem_cons] at hg
                      rcases hg with hg | rfl | hg <;>
                        first | exact ⟨g, by simp [hg], hga⟩ | exact ⟨.invDiag T a, by simp, hga⟩,
                    Or.inr ⟨.entry T a r, by simp, h.1, Or.inr rfl⟩,
                    Or.inr ⟨?_, fun q hqr ⟨g, hg, hga⟩ ↦ by
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with (hg | rfl | rfl | rfl | rfl | rfl) | hg
                      · exact ⟨g, by simp [hg], hga⟩
                      · exact ⟨.invDiag T a, by simp, hga.1, hga.2.resolve_right hqr.symm⟩
                      · exact ⟨.invDiag T a, by simp, hga.1, hga.2.resolve_left hqr.symm⟩
                      · exact ⟨.invDiag T a, by simp, hga⟩
                      · exact ⟨.invDiag T a, by simp,
                          fun hT ↦ hga.1 (Finset.mem_insert_of_mem hT), hga.2⟩
                      · exact absurd hga.2 hqr.symm
                      · exact ⟨g, by simp [hg], hga⟩, ?_⟩⟩
                  · simp only [ResTerm.offDiag, List.map_append, List.sum_append, List.map_cons,
                      List.sum_cons, List.map_nil, List.sum_nil, ResAtom.isOffDiag,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2.symm]; omega
                  · intro _; simp only [ResTerm.offDiag, List.map_append, List.sum_append,
                      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, ResAtom.isOffDiag,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2,
                      ite_eq_right_iff.mpr fun h' ↦ absurd h' h.2.symm]; omega
            · exact absurd h' hu_rest
private lemma expandAtomsAt_length_le {N : ℕ} (r : Fin N) (sgn : ℂ) (pref suf : List (ResAtom N)) :
    (expandAtomsAt r sgn pref suf).length ≤ suf.length + 1 := by
  induction suf generalizing pref with
  | nil => simp [expandAtomsAt]
  | cons f fs ih =>
      dsimp only [expandAtomsAt]; have := ih (pref ++ [f.mainAt r])
      cases f.remAt r <;> simp <;> omega
private lemma expandOverList_invariants {N : ℕ} (K : ℕ) (i : Fin N) (rs : List (Fin N))
    (hi : i ∉ rs) :
    let out := expandOverList K rs [{ sgn := 1, atoms := [.entry ∅ i i] }]
    out.length ≤ (4 * K + 2) ^ rs.length ∧
    ∀ u ∈ out, u.valid ∧ u.subset rs.toFinset ∧ u.atoms.length ≤ 4 * K + 1 ∧
      (∀ r ∈ rs, K ≤ u.offDiag ∨ u.allIndep r ∨ u.hasActive r) ∧
      (u.offDiag = 0 → u.sgn = 1 ∧ ∃ T ⊆ rs.toFinset, i ∉ T ∧ u.atoms = [.entry T i i]) ∧
      ((rs.toFinset.filter fun r ↦ u.hasActive r).card + 1 ≤ max 1 u.offDiag) := by
  suffices h : ∀ (L : List (Fin N)), i ∉ L →
      let out := expandOverList K L [{ sgn := 1, atoms := [.entry ∅ i i] }]
      out.length ≤ (4 * K + 2) ^ L.length ∧
      ∀ u ∈ out, u.valid ∧ u.subset L.toFinset ∧ u.atoms.length ≤ 4 * min u.offDiag K + 1 ∧
        (∀ r ∈ L, K ≤ u.offDiag ∨ u.allIndep r ∨ u.hasActive r) ∧
        (u.offDiag = 0 → u.sgn = 1 ∧ ∃ T ⊆ L.toFinset, i ∉ T ∧ u.atoms = [.entry T i i]) ∧
        ((L.toFinset.filter fun r ↦ u.hasActive r).card + 1 ≤ max 1 u.offDiag) ∧
        (∀ q : Fin N, q ∉ L → q ≠ i → ¬ u.hasActive q) by
    obtain ⟨hlen, hall⟩ := h rs hi; refine ⟨hlen, fun u hu ↦ ?_⟩
    obtain ⟨hv, hs, hal, hdich, h0, hact, _⟩ := hall u hu
    exact ⟨hv, hs, hal.trans (by omega), hdich, h0, hact⟩
  intro L; induction L using List.reverseRecOn with
  | nil =>
      intro _; refine ⟨by simp [expandOverList], fun u hu ↦ ?_⟩
      simp only [expandOverList, List.mem_singleton] at hu; subst hu
      refine ⟨⟨Or.inl rfl, by simp [ResAtom.valid]⟩, by simp [ResTerm.subset, ResAtom.subset],
        by simp [ResTerm.offDiag, ResAtom.isOffDiag], by simp,
        fun _ ↦ ⟨rfl, ∅, Finset.empty_subset _, Finset.notMem_empty i, rfl⟩,
        by simp [ResTerm.offDiag, ResAtom.isOffDiag], fun q _ hqi ⟨f, hf, hfa⟩ ↦ by
          simp only [List.mem_singleton] at hf; subst hf; simp [ResAtom.activeAt] at hfa
          exact hqi hfa.symm⟩
  | append_singleton L r ih =>
      intro hi_Lr
      have hi_L : i ∉ L := fun h ↦ hi_Lr (List.mem_append_left _ h)
      have hir : i ≠ r := fun h ↦ hi_Lr (List.mem_append_right _ (by simp [h]))
      obtain ⟨hlenL, hallL⟩ := ih hi_L
      have hexp_eq : expandOverList K (L ++ [r]) [{ sgn := 1, atoms := [.entry ∅ i i] }] =
          (expandOverList K L [{ sgn := 1, atoms := [.entry ∅ i i] }]).flatMap
            (expandTermAt K r) := by
        have hstep : ∀ (xs : List (Fin N)) (ts : List (ResTerm N)),
            expandOverList K (xs ++ [r]) ts = (expandOverList K xs ts).flatMap (expandTermAt K r) :=
          fun xs ↦ by induction xs with | nil => intro _; rfl | cons _ _ ihx => intro _; exact ihx _
        exact hstep L _
      rw [hexp_eq]; have hsub_eq : (L ++ [r]).toFinset = insert r L.toFinset := by ext x; simp
      refine ⟨?_, fun u hu ↦ ?_⟩
      · calc ((expandOverList K L [{ sgn := 1, atoms := [.entry ∅ i i] }]).flatMap
                (expandTermAt K r)).length
            = ((expandOverList K L [{ sgn := 1, atoms := [.entry ∅ i i] }]).map
                fun t ↦ (expandTermAt K r t).length).sum := List.length_flatMap
          _ ≤ (expandOverList K L [{ sgn := 1, atoms := [.entry ∅ i i] }]).length *
                (4 * K + 2) := by
              suffices ∀ ts : List (ResTerm N), (∀ t ∈ ts, (expandTermAt K r t).length ≤
                  4 * K + 2) → (ts.map fun t ↦ (expandTermAt K r t).length).sum ≤
                  ts.length * (4 * K + 2) from this _ fun t ht ↦ by
                obtain ⟨_, _, hal, _, _, _, _⟩ := hallL t ht
                dsimp only [expandTermAt]; split_ifs
                · simp
                · exact (expandAtomsAt_length_le r t.sgn [] t.atoms).trans (by omega)
              intro ts; induction ts with
              | nil => intro _; simp
              | cons a as iha =>
                  intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
                    one_mul]
                  exact Nat.add_le_add (h a List.mem_cons_self)
                    (iha fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) |> fun h1 ↦ by omega
          _ ≤ (4 * K + 2) ^ L.length * (4 * K + 2) := Nat.mul_le_mul_right _ hlenL
          _ = (4 * K + 2) ^ (L ++ [r]).length := by simp [pow_succ]
      · obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hu
        obtain ⟨ht_v, ht_s, ht_al, ht_dich, ht_0, ht_act, ht_no⟩ := hallL t ht
        dsimp only [expandTermAt] at hut; by_cases hK : K ≤ t.offDiag
        · simp only [hK, ite_true, List.mem_singleton] at hut; subst hut
          refine ⟨ht_v, fun f hf ↦ by
            rw [hsub_eq]; exact ResAtom.subset_trans (ht_s f hf) (Finset.subset_insert r _),
            ht_al, fun _ _ ↦ Or.inl hK, fun h0 ↦ by
              obtain ⟨hs, T, hT, hiT, ha⟩ := ht_0 h0
              exact ⟨hs, T, by rw [hsub_eq]; exact hT.trans (Finset.subset_insert r _), hiT, ha⟩,
            ?_, fun q hq hqi ↦ ht_no q (fun h ↦ hq (List.mem_append_left _ h)) hqi⟩
          have hflt : (L ++ [r]).toFinset.filter (fun q ↦ u.hasActive q) =
              L.toFinset.filter (fun q ↦ u.hasActive q) := by
            ext q; simp only [Finset.mem_filter, hsub_eq, Finset.mem_insert]
            by_cases hqr : q = r
            · subst q; simp only [true_or, true_and, iff_and_self]
              exact fun hact ↦ (em (r ∈ L)).elim List.mem_toFinset.mpr fun hrL ↦
                absurd hact (ht_no r hrL hir.symm)
            · simp [hqr]
          rw [hflt]; exact ht_act
        · simp only [hK, ite_false] at hut
          obtain ⟨hu_v, hu_s, hu_al, hu_ind, hu_act, hu_r, hbr⟩ :=
            expandAtomsAt_invariants r L.toFinset t.sgn ht_v.1 [] t.atoms (by simp) ht_v.2
              (by simp) ht_s (by simp) u hut
          simp only [List.nil_append, List.length_nil, zero_add] at hu_al hu_ind hu_act hbr
          have hdich : ∀ q ∈ L ++ [r], K ≤ u.offDiag ∨ u.allIndep q ∨ u.hasActive q := by
            intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hqL | rfl
            · rcases ht_dich q hqL with hKq | hind | hact
              · exact absurd hKq hK
              · exact Or.inr (Or.inl (hu_ind q hind))
              · exact (em (q = r)).elim (fun h ↦ h ▸ Or.inr hu_r) fun hqr ↦
                  Or.inr (Or.inr (hu_act q hqr hact))
            · exact Or.inr hu_r
          rcases hbr with ⟨hu_at, hu_sgn, hu_off⟩ | ⟨hu_off, hu_back, hu_z2⟩
          · have hmain_len : u.atoms.length = t.atoms.length := by rw [hu_at, List.length_map]
            have hmain_act (q : Fin N) (hqr : q ≠ r) : u.hasActive q ↔ t.hasActive q :=
              ⟨fun ⟨g, hg, hga⟩ ↦ by
                rw [hu_at, List.mem_map] at hg; obtain ⟨f, hf, rfl⟩ := hg; refine ⟨f, hf, ?_⟩
                cases f <;> dsimp only [ResAtom.mainAt] at hga <;> split_ifs at hga <;>
                  simpa [ResAtom.activeAt, hqr] using hga, hu_act q hqr⟩
            have hmain_no_r : r ∉ L → ¬ u.hasActive r := fun hrL ⟨g, hg, hga⟩ ↦ by
              rw [hu_at, List.mem_map] at hg; obtain ⟨f, hf, rfl⟩ := hg
              have hnot : ¬ f.activeAt r := fun h ↦ ht_no r hrL hir.symm ⟨f, hf, h⟩
              cases f <;> (dsimp only [ResAtom.mainAt] at hga; split_ifs at hga with h <;>
                [exact h.elim hga.1 fun hab ↦ (em (r ∈ _)).elim hga.1 fun hT ↦ hnot ⟨hT, hab⟩;
                 exact hga.1 (Finset.mem_insert_self r _)])
            refine ⟨hu_v, hsub_eq.symm ▸ hu_s, by rw [hmain_len, hu_off]; exact ht_al, hdich,
              fun h0 ↦ by
                rw [hu_off] at h0; obtain ⟨hs, T, hT, hiT, hat⟩ := ht_0 h0
                rw [hu_at, hat]; simp only [List.map_cons, List.map_nil, ResAtom.mainAt]; split_ifs
                · exact ⟨hu_sgn.trans hs, T, by
                    rw [hsub_eq]; exact hT.trans (Finset.subset_insert _ _), hiT, rfl⟩
                · exact ⟨hu_sgn.trans hs, insert r T, by
                    rw [hsub_eq]; exact Finset.insert_subset_insert r hT, by simp [hir, hiT], rfl⟩,
              ?_, fun q hq hqi ↦ (hmain_act q fun h ↦ hq (by simp [h])).not.mpr
                (ht_no q (fun h ↦ hq (List.mem_append_left _ h)) hqi)⟩
            have hflt : (L ++ [r]).toFinset.filter (fun q ↦ u.hasActive q) =
                L.toFinset.filter (fun q ↦ t.hasActive q) := by
              ext q; simp only [Finset.mem_filter, hsub_eq, Finset.mem_insert]
              by_cases hqr : q = r
              · subst q; simp only [true_or, true_and]
                by_cases hrL : r ∈ L
                · exact ⟨fun ⟨g, hg, hga⟩ ↦ ⟨List.mem_toFinset.mpr hrL, by
                    rw [hu_at, List.mem_map] at hg; obtain ⟨f, hf, rfl⟩ := hg; refine ⟨f, hf, ?_⟩
                    cases f <;> (dsimp only [ResAtom.mainAt] at hga; split_ifs at hga <;>
                      [exact hga; exact absurd (Finset.mem_insert_self r _) hga.1])⟩,
                    fun ⟨_, f, hf, hfa⟩ ↦ ⟨f.mainAt r, by rw [hu_at]; exact List.mem_map_of_mem hf,
                      by cases f <;> dsimp only [ResAtom.mainAt] <;>
                        simp only [Or.inr hfa.2, ite_true] <;> exact hfa⟩⟩
                · exact ⟨fun h ↦ absurd h (hmain_no_r hrL),
                    fun ⟨h, _⟩ ↦ absurd (List.mem_toFinset.mp h) hrL⟩
              · simp [hqr, hmain_act q hqr]
            rw [hflt, hu_off]; exact ht_act
          · change t.offDiag + 1 ≤ u.offDiag at hu_off
            have hcard_le : ((L ++ [r]).toFinset.filter fun q ↦ u.hasActive q).card ≤
                (L.toFinset.filter fun q ↦ t.hasActive q).card + 1 :=
              (Finset.card_le_card fun q hq ↦ by
                simp only [Finset.mem_filter, hsub_eq, Finset.mem_insert] at hq ⊢
                exact (em (q = r)).elim Or.inl fun hqr ↦
                  Or.inr ⟨hq.1.resolve_left hqr, hu_back q hqr hq.2⟩).trans
                (Finset.card_insert_le _ _)
            refine ⟨hu_v, hsub_eq.symm ▸ hu_s, by omega, hdich, fun h0 ↦ by omega, ?_,
              fun q hq hqi hqa ↦ ht_no q (fun h ↦ hq (List.mem_append_left _ h)) hqi
                (hu_back q (fun h ↦ hq (by simp [h])) hqa)⟩
            rcases Nat.eq_zero_or_pos t.offDiag with ht0 | htpos
            · have := hu_z2 ht0; have := ht_act; omega
            · have := ht_act; omega
private lemma minorResolvent_close_of_good {N p : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {z m : ℂ} (hz : 0 < z.im) {M₀ Ψ : ℝ} (hM₀ : 1 ≤ M₀)
    (hm_lo : M₀⁻¹ ≤ ‖m‖) (hΨ_nn : 0 ≤ Ψ) (hΨ_hi : Ψ ≤ (16 * ((p : ℝ) + 2) * M₀)⁻¹)
    (hdiag : ∀ a : Fin N, ‖(M - z • 1)⁻¹ a a - m‖ ≤ (4 * M₀)⁻¹)
    (hoff : ∀ a b : Fin N, a ≠ b → ‖(M - z • 1)⁻¹ a b‖ ≤ Ψ) :
    ∀ T : Finset (Fin N), T.card ≤ 2 * p + 1 → ∀ a b : Fin N, a ∉ T → b ∉ T →
      (a = b → ‖twMinorRes₁ M T z a a - (M - z • 1)⁻¹ a a‖ ≤
        ((T.card : ℝ) / (2 * (p : ℝ) + 2)) * Ψ) ∧
      (a ≠ b → ‖twMinorRes₁ M T z a b‖ ≤ (1 + (T.card : ℝ) / (2 * (p : ℝ) + 2)) * Ψ) := by
  have hM₀_pos : 0 < M₀ := by positivity
  have h2p2_pos : (0 : ℝ) < 2 * (p : ℝ) + 2 := by positivity
  have hΨ_q : Ψ ≤ (4 * M₀)⁻¹ := hΨ_hi.trans (inv_anti₀ (by positivity) (by nlinarith))
  intro T; induction T using Finset.induction_on with
  | empty =>
      intro _ a b _ _; refine ⟨fun _ ↦ by simp [twMinorRes_empty₁], fun hab ↦ ?_⟩
      simpa [twMinorRes_empty₁] using hoff a b hab
  | @insert r T hr ih =>
      intro hcard a b ha hb; rw [Finset.card_insert_of_notMem hr] at hcard ⊢
      have hT_card : T.card ≤ 2 * p + 1 := by omega
      have hih := ih hT_card
      have hdiv_le : (T.card : ℝ) / (2 * (p : ℝ) + 2) ≤ 1 := (div_le_one h2p2_pos).mpr (by
        have : (T.card : ℝ) ≤ ((2 * p + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at this; linarith)
      have har : a ≠ r := fun h ↦ ha (h ▸ Finset.mem_insert_self r T)
      have hbr : b ≠ r := fun h ↦ hb (h ▸ Finset.mem_insert_self r T)
      have haT : a ∉ T := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have hbT : b ∉ T := fun h ↦ hb (Finset.mem_insert_of_mem h)
      have hGrr_lo : M₀⁻¹ / 2 ≤ ‖twMinorRes₁ M T z r r‖ := by
        have h1 : ‖twMinorRes₁ M T z r r - (M - z • 1)⁻¹ r r‖ ≤ Ψ :=
          ((hih r r hr hr).1 rfl).trans (by nlinarith)
        have h2 : ‖twMinorRes₁ M T z r r - m‖ ≤ (4 * M₀)⁻¹ + (4 * M₀)⁻¹ := by
          rw [show twMinorRes₁ M T z r r - m =
            (twMinorRes₁ M T z r r - (M - z • 1)⁻¹ r r) + ((M - z • 1)⁻¹ r r - m) by ring]
          exact (norm_add_le _ _).trans (by linarith [hdiag r])
        rw [norm_sub_rev] at h2; rw [mul_inv] at h2
        linarith [norm_sub_norm_le m (twMinorRes₁ M T z r r)]
      have har_bd : ‖twMinorRes₁ M T z a r‖ ≤ 2 * Ψ :=
        ((hih a r haT hr).2 har).trans (by nlinarith)
      have hrb_bd : ‖twMinorRes₁ M T z r b‖ ≤ 2 * Ψ :=
        ((hih r b hr hbT).2 hbr.symm).trans (by nlinarith)
      have hquot : ‖twMinorRes₁ M T z a r * twMinorRes₁ M T z r b /
          twMinorRes₁ M T z r r‖ ≤ (2 * (p : ℝ) + 2)⁻¹ * Ψ := by
        rw [norm_div, norm_mul]
        refine (div_le_div₀ (by positivity) (mul_le_mul har_bd hrb_bd (norm_nonneg _)
          (by positivity)) (by positivity) hGrr_lo).trans ?_
        rw [show (2 * Ψ) * (2 * Ψ) / (M₀⁻¹ / 2) = 8 * M₀ * Ψ * Ψ by field_simp [hM₀_pos.ne']; ring]
        have hcoef : 8 * M₀ * Ψ ≤ (2 * (p : ℝ) + 2)⁻¹ := by
          have hΨ2 : Ψ * (8 * M₀ * (2 * (p : ℝ) + 2)) ≤ 1 :=
            (mul_le_mul_of_nonneg_right hΨ_hi (by positivity)).trans
              (by rw [inv_mul_le_iff₀ (by positivity)]; nlinarith)
          rw [← one_div, le_div_iff₀ h2p2_pos]; linarith
        exact mul_le_mul_of_nonneg_right hcoef hΨ_nn
      have hschur := minorResolvent_schur_expand hM hz.ne' T r a b har hbr
      refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
      · subst hab; rw [show twMinorRes₁ M (insert r T) z a a - (M - z • 1)⁻¹ a a =
          (twMinorRes₁ M T z a a - (M - z • 1)⁻¹ a a) -
            twMinorRes₁ M T z a r * twMinorRes₁ M T z r a / twMinorRes₁ M T z r r by
          linear_combination -hschur]
        refine ((norm_sub_le _ _).trans (add_le_add ((hih a a haT haT).1 rfl) hquot)).trans_eq ?_
        push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      · rw [show twMinorRes₁ M (insert r T) z a b = twMinorRes₁ M T z a b -
          twMinorRes₁ M T z a r * twMinorRes₁ M T z r b / twMinorRes₁ M T z r r by
          linear_combination -hschur]
        refine ((norm_sub_le _ _).trans (add_le_add ((hih a b haT hbT).2 hab) hquot)).trans_eq ?_
        push_cast; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
private lemma card_tuples_image_eq_le (N p k : ℕ) :
    ((Finset.univ : Finset (Fin (2 * p) → Fin N)).filter
      fun I ↦ (Finset.univ.image I).card = k).card ≤ N ^ k * (2 * p) ^ (2 * p) := by
  let S := (Finset.univ : Finset (Fin (2 * p) → Fin N)).filter
    fun I ↦ (Finset.univ.image I).card = k
  by_cases hk : k ≤ 2 * p
  · let T := (Fin k → Fin N) × (Fin (2 * p) → Fin k)
    let φ : {I // I ∈ S} → T := fun ⟨I, hI⟩ ↦
      let hc : (Finset.univ.image I).card = k := (Finset.mem_filter.mp hI).2
      (fun j ↦ ((Finset.univ.image I).orderIsoOfFin hc j).val,
        fun t ↦ ((Finset.univ.image I).orderIsoOfFin hc).symm
          ⟨I t, Finset.mem_image_of_mem I (Finset.mem_univ t)⟩)
    have hφ : Function.Injective φ := fun ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ heq ↦ Subtype.ext (funext fun t ↦ by
      have h1 := congr_fun (congr_arg Prod.fst heq) ((φ ⟨I₁, hI₁⟩).2 t)
      have h2 := congr_fun (congr_arg Prod.snd heq) t
      have ha : (φ ⟨I₁, hI₁⟩).1 ((φ ⟨I₁, hI₁⟩).2 t) = I₁ t := by simp [φ]
      have hb : (φ ⟨I₂, hI₂⟩).1 ((φ ⟨I₂, hI₂⟩).2 t) = I₂ t := by simp [φ]
      dsimp only; rw [← ha, ← hb, h1, h2])
    have hcard_le : S.card ≤ Fintype.card T := by
      rw [← Fintype.card_coe]; exact Fintype.card_le_of_injective φ hφ
    exact hcard_le.trans ((by simp [T, Fintype.card_prod, Fintype.card_fin] :
      Fintype.card T = N ^ k * k ^ (2 * p)) ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
  · have hemp : S = ∅ := Finset.filter_eq_empty_iff.mpr fun I _ hc ↦
      hk (hc ▸ Finset.card_image_le.trans (by simp))
    change S.card ≤ _; rw [hemp, Finset.card_empty]; exact Nat.zero_le _
private lemma resTerm_det_raw_le {N : ℕ} {B : ℝ} (hB : 0 ≤ B) {z : ℂ} (hz : 0 < z.im)
    (u : ResTerm N) (hu_v : u.valid) (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian)
    (hMb : ∀ a b, ‖M a b‖ ≤ B) :
    ‖u.eval M z‖ ≤ (2 + z.im⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im) ^ u.atoms.length := by
  set D_det := 2 + z.im⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im
  have hatom (f : ResAtom N) : ‖f.eval M z‖ ≤ D_det := by
    cases f with
    | entry T a b =>
        exact (norm_minorResolvent_le hMh T hz a b).trans (by
          dsimp only [D_det]
          linarith [norm_nonneg z, show 0 ≤ (N : ℝ) * B ^ 2 / z.im by positivity])
    | invDiag T a =>
        exact (tw_norm_inv_mRes_self_le₁ hMh hB hMb T hz a).trans
          (by dsimp only [D_det]; linarith [inv_nonneg.mpr hz.le])
  dsimp only [ResTerm.eval]; rw [norm_mul, show ‖u.sgn‖ = 1 by
    rcases hu_v.1 with h | h <;> simp [h], one_mul]
  suffices ∀ L : List (ResAtom N), ‖(L.map (ResAtom.eval M z)).prod‖ ≤ D_det ^ L.length from
    this u.atoms
  intro L; induction L with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
      exact mul_le_mul (hatom f) ih (norm_nonneg _) (by positivity)
private lemma resTerm_det_eval_le {N : ℕ} (p : ℕ) {S : Matrix (Fin N) (Fin N) ℝ}
    (hS_nn : ∀ a b, 0 ≤ S a b) {B : ℝ} (hB : 0 ≤ B) {z : ℂ} (hz : 0 < z.im)
    (u : ResTerm N) (hu_v : u.valid) (hu_len : u.atoms.length ≤ 8 * p + 5)
    (hu_0len : u.offDiag = 0 → u.atoms.length = 1) (M : Matrix (Fin N) (Fin N) ℂ)
    (hMh : M.IsHermitian) (hMb : ∀ a b, ‖M a b‖ ≤ B) :
    ‖u.evalCentered S M z‖ ≤ (2 + z.im⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im) ^ (8 * p + 5) := by
  set D_det := 2 + z.im⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im
  have hD2 : 2 ≤ D_det := by
    dsimp only [D_det]
    linarith [inv_nonneg.mpr hz.le, norm_nonneg z, show 0 ≤ (N : ℝ) * B ^ 2 / z.im by positivity]
  have hev := resTerm_det_raw_le hB hz u hu_v M hMh hMb
  dsimp only [ResTerm.evalCentered]; split_ifs with h0
  · rw [hu_0len h0, pow_one] at hev
    have h1 : ‖u.eval M z‖ ≤ D_det ^ (8 * p + 5) :=
      hev.trans (le_self_pow₀ (by linarith) (by omega))
    rcases u.atoms with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact h1
    · cases a with
      | entry T i _ =>
          have hm : ‖minorDiagApprox S M T z i‖ ≤ D_det :=
            (norm_minorDiagApprox_le hS_nn hMh hz T i).trans (by
              dsimp only [D_det]
              linarith [norm_nonneg z, show 0 ≤ (N : ℝ) * B ^ 2 / z.im by positivity])
          exact ((norm_sub_le _ _).trans (by linarith)).trans
            ((by nlinarith : 2 * D_det ≤ D_det ^ 2).trans
              (pow_le_pow_right₀ (by linarith) (by omega)))
      | invDiag _ _ => exact h1
    · exact h1
  · exact hev.trans (pow_le_pow_right₀ (by linarith) hu_len)
private lemma resTerm_good_eval_le {N p : ℕ} {S_var : Matrix (Fin N) (Fin N) ℝ} {c₂ c₃ M₀ Ψ : ℝ}
    (hS_nn : ∀ a b, 0 ≤ S_var a b) (hS_row : ∀ a, |∑ k, S_var a k - 1| ≤ c₃ / (N : ℝ))
    (hS_var : ∀ a b, S_var a b ≤ c₂ / (N : ℝ)) (hc₃_N : c₃ / (N : ℝ) ≤ 1)
    (hc₂_N : (2 * (p : ℝ) + 1) * (c₂ / (N : ℝ)) ≤ Ψ) {z : ℂ} (hz : 0 < z.im) (hM₀ : 1 ≤ M₀)
    (hm_lo : M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖) (hΨ_pos : 0 < Ψ)
    (hΨ_hi : Ψ ≤ (16 * ((p : ℝ) + 2) * M₀)⁻¹) (u : ResTerm N) (hu_v : u.valid)
    (hu_len : u.atoms.length ≤ 8 * p + 5) (S : Finset (Fin N)) (hS_card : S.card ≤ 2 * p)
    (hu_sub : u.subset S)
    (hu_0 : u.offDiag = 0 → u.sgn = 1 ∧ ∃ T ⊆ S, ∃ i ∉ T, u.atoms = [.entry T i i])
    (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian)
    (hdiag : ∀ a : Fin N, ‖(M - z • 1)⁻¹ a a - resolventTransform (semicircleReal 0 1) z‖ ≤
      (4 * M₀)⁻¹) (hoff : ∀ a b : Fin N, a ≠ b → ‖(M - z • 1)⁻¹ a b‖ ≤ Ψ)
    (hschur : ∀ a : Fin N, ‖goeWignerSchurError M S_var z a‖ ≤ Ψ) :
    ‖u.evalCentered S_var M z‖ ≤ (2 * M₀ + 2) ^ (8 * p + 5) * (2 * Ψ) ^ max 1 u.offDiag := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_lt : ‖m‖ < 1 := tw_norm_resTrans_sc_lt_one₁ hz
  have hΨ_q : Ψ ≤ (4 * M₀)⁻¹ := hΨ_hi.trans (inv_anti₀ (by positivity) (by nlinarith))
  have hq4 : (4 * M₀)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hcl := minorResolvent_close_of_good hMh hz hM₀ hm_lo hΨ_pos.le hΨ_hi hdiag hoff
  have hT_div (T : Finset (Fin N)) (hcard : T.card ≤ 2 * p + 1) :
      (T.card : ℝ) / (2 * (p : ℝ) + 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by
      have : (T.card : ℝ) ≤ ((2 * p + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this; linarith)
  have hT_diag (T : Finset (Fin N)) (hcard : T.card ≤ 2 * p + 1) (a : Fin N) (ha : a ∉ T) :
      ‖twMinorRes₁ M T z a a - (M - z • 1)⁻¹ a a‖ ≤ Ψ :=
    ((hcl T hcard a a ha ha).1 rfl).trans (by nlinarith [hT_div T hcard])
  have hT_off (T : Finset (Fin N)) (hcard : T.card ≤ 2 * p + 1) (a b : Fin N) (ha : a ∉ T)
      (hb : b ∉ T) (hab : a ≠ b) : ‖twMinorRes₁ M T z a b‖ ≤ 2 * Ψ :=
    ((hcl T hcard a b ha hb).2 hab).trans (by nlinarith [hT_div T hcard])
  have hGaa_le2 (a : Fin N) : ‖(M - z • 1)⁻¹ a a‖ ≤ 2 := by
    linarith [norm_sub_norm_le ((M - z • 1)⁻¹ a a) m, hdiag a]
  dsimp only [ResTerm.evalCentered]; split_ifs with h0
  · obtain ⟨hsgn, T, hTS, i, hiT, hat⟩ := hu_0 h0
    rw [show max 1 u.offDiag = 1 by omega, pow_one, hat]
    have hTcard : T.card ≤ 2 * p := (Finset.card_le_card hTS).trans hS_card
    have hiTcard : (insert i T).card ≤ 2 * p + 1 := by
      rw [Finset.card_insert_of_notMem hiT]; omega
    have h1 : ‖twMinorRes₁ M T z i i - (M - z • 1)⁻¹ i i‖ ≤ Ψ :=
      hT_diag T (by omega) i hiT
    set D₁ := ((M - z • 1)⁻¹ i i)⁻¹
    set D₂ := -z - ∑ k ∈ Finset.univ \ insert i T,
      (S_var i k : ℂ) * twMinorRes₁ M (insert i T) z k k
    have hDdiff : D₁ - D₂ = goeWignerSchurError M S_var z i -
        (∑ k ∈ insert i T, (S_var i k : ℂ) * (M - z • 1)⁻¹ k k) +
        ∑ k ∈ Finset.univ \ insert i T,
          (S_var i k : ℂ) * (twMinorRes₁ M (insert i T) z k k - (M - z • 1)⁻¹ k k) := by
      have hD1 := inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hMh S_var hz.ne' i
      have hsplit : ∑ k : Fin N, (S_var i k : ℂ) * (M - z • 1)⁻¹ k k =
          (∑ k ∈ insert i T, (S_var i k : ℂ) * (M - z • 1)⁻¹ k k) +
          ∑ k ∈ Finset.univ \ insert i T, (S_var i k : ℂ) * (M - z • 1)⁻¹ k k := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (insert i T))]
      dsimp only [D₁, D₂]; rw [hD1, hsplit, Finset.sum_congr rfl fun k _ ↦ mul_sub _ _ _,
        Finset.sum_sub_distrib]; ring
    have hD_bd : ‖D₁ - D₂‖ ≤ 5 * Ψ := by
      rw [hDdiff]
      have ht2 : ‖∑ k ∈ insert i T, (S_var i k : ℂ) * (M - z • 1)⁻¹ k k‖ ≤ 2 * Ψ := by
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ c₂ / (N : ℝ) * 2)
          fun k _ ↦ ?_)).trans ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i k)]
          exact mul_le_mul (hS_var i k) (hGaa_le2 k) (norm_nonneg _)
            (le_trans (hS_nn i k) (hS_var i k))
        · rw [Finset.sum_const, nsmul_eq_mul]
          have : ((insert i T).card : ℝ) ≤ 2 * (p : ℝ) + 1 := by exact_mod_cast hiTcard
          have : 0 ≤ c₂ / (N : ℝ) := (hS_nn i i).trans (hS_var i i); nlinarith
      have ht3 : ‖∑ k ∈ Finset.univ \ insert i T, (S_var i k : ℂ) *
            (twMinorRes₁ M (insert i T) z k k - (M - z • 1)⁻¹ k k)‖ ≤ 2 * Ψ := by
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun k ↦ S_var i k * Ψ)
          fun k hk ↦ ?_)).trans ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i k)]
          exact mul_le_mul_of_nonneg_left
            (hT_diag (insert i T) hiTcard k (Finset.mem_sdiff.mp hk).2) (hS_nn i k)
        · rw [← Finset.sum_mul]
          have : ∑ k ∈ Finset.univ \ insert i T, S_var i k ≤ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k _ _ ↦
              hS_nn i k).trans (by linarith [(abs_le.mp (hS_row i)).2])
          nlinarith
      exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hschur i) ht2)) ht3)).trans (by linarith)
    have hGne : (M - z • 1)⁻¹ i i ≠ 0 := hMh.inv_sub_smul_one_apply_self_ne_zero hz.ne' i
    have hD1_ge : (1 : ℝ) / 2 ≤ ‖D₁‖ := by
      dsimp only [D₁]; rw [norm_inv]
      exact (inv_anti₀ (norm_pos_iff.mpr hGne) (hGaa_le2 i)).trans_eq' (by norm_num)
    have hD2_ge : (1 : ℝ) / 4 ≤ ‖D₂‖ := by
      have := hΨ_hi.trans (inv_anti₀ (by norm_num) (by nlinarith : (20 : ℝ) ≤ 16 * (p + 2) * M₀))
      linarith [norm_sub_norm_le D₁ D₂]
    have hD2_ne : D₂ ≠ 0 := norm_pos_iff.mp (by linarith)
    have h2 : ‖(M - z • 1)⁻¹ i i - minorDiagApprox S_var M T z i‖ ≤ 40 * Ψ := by
      rw [show (M - z • 1)⁻¹ i i - minorDiagApprox S_var M T z i =
        (M - z • 1)⁻¹ i i * D₂⁻¹ * (D₂ - D₁) by
        change (M - z • 1)⁻¹ i i - D₂⁻¹ = _
        rw [mul_sub, mul_assoc ((M - z • 1)⁻¹ i i), inv_mul_cancel₀ hD2_ne, mul_one,
          mul_right_comm ((M - z • 1)⁻¹ i i), mul_inv_cancel₀ hGne, one_mul],
        norm_mul, norm_mul, norm_inv, norm_sub_rev D₂ D₁]
      have hD2inv : ‖D₂‖⁻¹ ≤ 4 := (inv_anti₀ (by norm_num) hD2_ge).trans_eq (by norm_num)
      have h8 : ‖(M - z • 1)⁻¹ i i‖ * ‖D₂‖⁻¹ ≤ 8 :=
        (mul_le_mul (hGaa_le2 i) hD2inv (by positivity) (by norm_num)).trans_eq (by norm_num)
      linarith [mul_le_mul h8 hD_bd (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)]
    have htot : ‖u.eval M z - minorDiagApprox S_var M T z i‖ ≤ 41 * Ψ := by
      rw [show u.eval M z = twMinorRes₁ M T z i i by
        dsimp only [ResTerm.eval]; rw [hsgn, hat]; simp [ResAtom.eval],
        show twMinorRes₁ M T z i i - minorDiagApprox S_var M T z i =
          (twMinorRes₁ M T z i i - (M - z • 1)⁻¹ i i) +
            ((M - z • 1)⁻¹ i i - minorDiagApprox S_var M T z i) by ring]
      exact (norm_add_le _ _).trans (by linarith)
    have hpow : (64 : ℝ) ≤ (2 * M₀ + 2) ^ (8 * p + 5) :=
      (by norm_num : (64 : ℝ) = 4 ^ 3).le.trans
        ((pow_le_pow_left₀ (by norm_num) (by linarith : (4 : ℝ) ≤ 2 * M₀ + 2) 3).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))
    nlinarith
  · rw [show max 1 u.offDiag = u.offDiag by omega]
    dsimp only [ResTerm.eval]; rw [norm_mul, show ‖u.sgn‖ = 1 by
      rcases hu_v.1 with h | h <;> simp [h], one_mul]
    suffices ∀ L : List (ResAtom N), (∀ f ∈ L, f.valid) → (∀ f ∈ L, f.subset S) →
        ‖(L.map (ResAtom.eval M z)).prod‖ ≤
          (2 * M₀ + 2) ^ L.length * (2 * Ψ) ^ (L.map ResAtom.isOffDiag).sum from
      (this u.atoms hu_v.2 hu_sub).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) hu_len) (by positivity))
    intro L hLv hLs; induction L with
    | nil => simp
    | cons f fs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, pow_succ',
          pow_add, norm_mul]
        have hih := ih (fun g hg ↦ hLv g (List.mem_cons_of_mem _ hg))
          (fun g hg ↦ hLs g (List.mem_cons_of_mem _ hg))
        have hfv := hLv f List.mem_cons_self; have hfs := hLs f List.mem_cons_self
        have hf_bd : ‖f.eval M z‖ ≤ (2 * M₀ + 2) * (2 * Ψ) ^ f.isOffDiag := by
          cases f with
          | entry T a b =>
              have hTc : T.card ≤ 2 * p + 1 :=
                ((Finset.card_le_card hfs).trans hS_card).trans (by omega)
              dsimp only [ResAtom.eval, ResAtom.isOffDiag]; split_ifs with hab
              · subst hab; rw [pow_zero, mul_one]
                linarith [norm_sub_norm_le (twMinorRes₁ M T z a a) ((M - z • 1)⁻¹ a a),
                  hT_diag T hTc a hfv.1, hGaa_le2 a, hΨ_q]
              · rw [pow_one]; nlinarith [hT_off T hTc a b hfv.1 hfv.2 hab]
          | invDiag T a =>
              have hTc : T.card ≤ 2 * p + 1 :=
                ((Finset.card_le_card hfs).trans hS_card).trans (by omega)
              dsimp only [ResAtom.eval, ResAtom.isOffDiag]; rw [pow_zero, mul_one, norm_inv]
              have hdiff : ‖twMinorRes₁ M T z a a - m‖ ≤ (4 * M₀)⁻¹ + (4 * M₀)⁻¹ := by
                rw [show twMinorRes₁ M T z a a - m =
                  (twMinorRes₁ M T z a a - (M - z • 1)⁻¹ a a) + ((M - z • 1)⁻¹ a a - m) by ring]
                exact (norm_add_le _ _).trans (by linarith [hT_diag T hTc a hfv, hdiag a])
              rw [norm_sub_rev] at hdiff; rw [mul_inv] at hdiff
              have hinv := inv_anti₀ (by positivity)
                (by linarith [norm_sub_norm_le m (twMinorRes₁ M T z a a)] :
                  M₀⁻¹ / 2 ≤ ‖twMinorRes₁ M T z a a‖)
              rw [inv_div, div_inv_eq_mul] at hinv; linarith
        exact (mul_le_mul hf_bd hih (norm_nonneg _) (by positivity)).trans_eq (by ring)
private lemma isHermitian_insertRowCol_zeroRowsCols {Ω : Type*} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hherm : ∀ ω, (H ω).IsHermitian)
    (i : Fin N) (ω ω' : Ω) :
    (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)).IsHermitian :=
  isHermitian_insertRowCol (isHermitian_zeroRowsCols (hherm ω) {i}) i _
private lemma norm_insertRowCol_zeroRowsCols_le {Ω : Type*} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) (i : Fin N) (ω ω' : Ω) (a b : Fin N) :
    ‖insertRowCol i (zeroRowsCols (H ω) {i}) (fun c ↦ (H ω' c i).re) a b‖ ≤ B := by
  rw [insertRowCol_def, zeroRowsCols_def]; split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbound ω' b i)
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbound ω' a i)
  · simpa using hB
  · exact hbound ω a b
private abbrev flucBadSet {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (z : ℂ) (M₀ Ψ : ℝ) : Set Ω :=
  {ω | (∃ a : Fin N,
      (4 * M₀)⁻¹ < ‖(H ω - z • 1)⁻¹ a a - resolventTransform (semicircleReal 0 1) z‖) ∨
    (∃ a b : Fin N, a ≠ b ∧ Ψ < ‖(H ω - z • 1)⁻¹ a b‖) ∨
    (∃ a : Fin N, Ψ < ‖goeWignerSchurError (H ω) (fun i j ↦ ∫ ω', ‖H ω' i j‖ ^ 2 ∂P) z a‖)}
private lemma fluctuation_averaging_branch_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B M₀ Ψ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    {z : ℂ} (hz : 0 < z.im) {p : ℕ} (hp : 1 ≤ p) (hM₀ : 1 ≤ M₀)
    (hm_lo : M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    (hΨ_pos : 0 < Ψ) (hΨ_hi : Ψ ≤ (16 * ((p : ℝ) + 2) * M₀)⁻¹)
    (hc₃_N : c₃ / (N : ℝ) ≤ 1) (hc₂_N : (2 * (p : ℝ) + 1) * (c₂ / (N : ℝ)) ≤ Ψ)
    (I : Fin (2 * p) → Fin N) (U : Fin (2 * p) → ResTerm N)
    (hU : ∀ t : Fin (2 * p),
      let rs := ((Finset.univ.image I).erase (I t)).toList
      (U t).valid ∧ (U t).subset rs.toFinset ∧ (U t).atoms.length ≤ 4 * (2 * p + 1) + 1 ∧
        (∀ r ∈ rs, 2 * p + 1 ≤ (U t).offDiag ∨ (U t).allIndep r ∨ (U t).hasActive r) ∧
        ((U t).offDiag = 0 → (U t).sgn = 1 ∧ ∃ T ⊆ rs.toFinset, I t ∉ T ∧
          (U t).atoms = [.entry T (I t) (I t)]) ∧
        (rs.toFinset.filter fun r ↦ (U t).hasActive r).card + 1 ≤ max 1 (U t).offDiag) :
    let S_var : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
    let D_det := 2 + z.im⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im
    let S := Finset.univ.image I
    let S_sing := S.filter fun r ↦ (Finset.univ.filter fun t ↦ I t = r).card = 1
    let σ : Fin (2 * p) → ℂ → ℂ := fun t x ↦ if t.val < p then x else star x
    ‖∫ ω, ∏ t : Fin (2 * p),
        σ t (flucRow H P (I t) (fun M ↦ (U t).evalCentered S_var M z) (H ω)) ∂P‖ ≤
      (4 * (2 * M₀ + 2) ^ (8 * p + 5)) ^ (2 * p) * (2 * Ψ) ^ (2 * p + S_sing.card) +
      (8 * D_det ^ (8 * p + 5)) ^ (2 * p) * P.real (flucBadSet H P z M₀ Ψ) := by
  intro S_var D_det S S_sing σ
  set m := resolventTransform (semicircleReal 0 1) z
  set G_bad : Set Ω := flucBadSet H P z M₀ Ψ
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, hrow, _, hvar⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hS_nn (a b : Fin N) : 0 ≤ S_var a b := integral_nonneg fun _ ↦ sq_nonneg _
  have h2Ψ_le1 : 2 * Ψ ≤ 1 := by
    have := hΨ_hi.trans (inv_anti₀ (by norm_num) (by nlinarith : (2 : ℝ) ≤ 16 * (p + 2) * M₀))
    linarith
  have hD_ge1 : 1 ≤ D_det := by
    dsimp only [D_det]
    linarith [inv_nonneg.mpr hz.le, norm_nonneg z, show 0 ≤ (N : ℝ) * B ^ 2 / z.im by positivity]
  have hH_m : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a b
  have hins_herm := isHermitian_insertRowCol_zeroRowsCols hherm
  have hins_bd := norm_insertRowCol_zeroRowsCols_le hB hbound
  have hS_card : S.card ≤ 2 * p := Finset.card_image_le.trans (by simp)
  have h0len (t : Fin (2 * p)) (h0 : (U t).offDiag = 0) : (U t).atoms.length = 1 := by
    obtain ⟨_, _, _, _, hat⟩ := (hU t).2.2.2.2.1 h0; rw [hat]; rfl
  have hdet_u (t : Fin (2 * p)) (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian)
      (hMb : ∀ a b, ‖M a b‖ ≤ B) : ‖(U t).evalCentered S_var M z‖ ≤ D_det ^ (8 * p + 5) :=
    resTerm_det_eval_le p hS_nn hB hz _ (hU t).1 (by have := (hU t).2.2.1; omega) (h0len t)
      M hMh hMb
  by_cases hkill : ∃ r ∈ S_sing, ∀ t : Fin (2 * p), I t ≠ r → (U t).allIndep r
  · obtain ⟨r, hr_sing, hr_all⟩ := hkill
    obtain ⟨t₀, ht₀_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hr_sing).2
    have ht₀_val : I t₀ = r := (Finset.mem_filter.mp (by rw [ht₀_eq]; simp : t₀ ∈ _)).2
    have hother (t : Fin (2 * p)) (ht : t ≠ t₀) : I t ≠ r := fun h ↦ ht <| by
      have hm : t ∈ Finset.univ.filter fun s : Fin (2 * p) ↦ I s = r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩
      simpa [ht₀_eq] using hm
    let g : Matrix (Fin N) (Fin N) ℂ → ℂ := fun M ↦
      ∏ t ∈ Finset.univ.erase t₀, σ t (flucRow H P (I t) (fun A ↦ (U t).evalCentered S_var A z) M)
    let f : Matrix (Fin N) (Fin N) ℂ → ℂ := fun M ↦ σ t₀ ((U t₀).evalCentered S_var M z)
    have hprod_eq (ω : Ω) : (∏ t : Fin (2 * p),
        σ t (flucRow H P (I t) (fun A ↦ (U t).evalCentered S_var A z) (H ω))) =
        g (H ω) * flucRow H P r f (H ω) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), mul_comm]; congr 1
      rw [ht₀_val]; dsimp only [f, σ]; split_ifs <;> [rfl; exact flucRow_star r _ _]
    have hg_ind (A A' : Matrix (Fin N) (Fin N) ℂ) (h : zeroRowsCols A {r} = zeroRowsCols A' {r}) :
        g A = g A' := Finset.prod_congr rfl fun t ht ↦ by
      congr 1; exact flucRow_eq_of_zeroRowsCols_eq (I t) r (fun B B' hB' ↦
        (U t).evalCentered_eq_of_allIndep S_var (hr_all t (hother t (Finset.mem_erase.mp ht).1))
          hB' z) h
    have hg_m : Measurable g := Finset.measurable_prod _ fun t _ ↦ by
      have hb := measurable_flucRow (P := P) hmeas (I t) ((U t).measurable_evalCentered S_var z)
      dsimp only [σ]; split_ifs <;> [exact hb; exact Complex.continuous_conj.measurable.comp hb]
    have hf_m : Measurable f := by
      dsimp only [f, σ]; split_ifs <;>
        [exact (U t₀).measurable_evalCentered S_var z;
         exact Complex.continuous_conj.measurable.comp ((U t₀).measurable_evalCentered S_var z)]
    set C0 := (2 * D_det ^ (8 * p + 5)) ^ (2 * p)
    have hDp : 1 ≤ D_det ^ (8 * p + 5) := one_le_pow₀ hD_ge1
    have hge1 : 1 ≤ 2 * D_det ^ (8 * p + 5) := by linarith only [hDp]
    have hzero : ∫ ω, g (H ω) * flucRow H P r f (H ω) ∂P = 0 :=
      integral_mul_flucRow_eq_zero hW hreal r hg_m hf_m hg_ind (C := C0)
        (fun ω ↦ by
          dsimp only [g]; rw [norm_prod]
          refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ by
            have hbd := norm_flucRow_le (P := P) (H := H)
              (f := fun M ↦ (U t).evalCentered S_var M z) (I t)
              (hdet_u t (H ω) (hherm ω) (hbound ω))
              (fun ω' ↦ hdet_u t _ (hins_herm (I t) ω ω') (hins_bd (I t) ω ω'))
            dsimp only [σ]; split_ifs <;> [exact hbd; exact (norm_star _).trans_le hbd]).trans ?_
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_right₀ hge1 (by omega))
        (fun ω ω' ↦ by
          have hbd := hdet_u t₀ _ (hins_herm r ω ω') (hins_bd r ω ω')
          exact (by dsimp only [f, σ]; split_ifs <;> [exact hbd; exact (norm_star _).trans_le hbd] :
            ‖f (insertRowCol r (zeroRowsCols (H ω) {r}) (fun a ↦ (H ω' a r).re))‖ ≤
              D_det ^ (8 * p + 5)).trans ((by linarith only [hDp] :
            D_det ^ (8 * p + 5) ≤ 2 * D_det ^ (8 * p + 5)).trans (le_self_pow₀ hge1 (by omega))))
    rw [show (fun ω ↦ ∏ t, σ t (flucRow H P (I t) (fun A ↦ (U t).evalCentered S_var A z) (H ω))) =
      fun ω ↦ g (H ω) * flucRow H P r f (H ω) from funext hprod_eq, hzero, norm_zero]; positivity
  · push Not at hkill
    let G_mat : Set (Matrix (Fin N) (Fin N) ℂ) :=
      {M | M.IsHermitian ∧ (∀ a b : Fin N, ‖M a b‖ ≤ B) ∧
        (∀ a : Fin N, ‖(M - z • 1)⁻¹ a a - m‖ ≤ (4 * M₀)⁻¹) ∧
        (∀ a b : Fin N, a ≠ b → ‖(M - z • 1)⁻¹ a b‖ ≤ Ψ) ∧
        (∀ a : Fin N, ‖goeWignerSchurError M S_var z a‖ ≤ Ψ)}
    have hG_mat_m : MeasurableSet G_mat := by
      have hH_set : MeasurableSet {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} := by
        rw [show {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} =
            ⋂ a, ⋂ b, {M | star (M b a) = M a b} by
          ext M; simp only [mem_ofPred_eq, mem_iInter, Matrix.IsHermitian]
          refine ⟨fun h a b ↦ ?_, fun h ↦ Matrix.ext fun a b ↦ ?_⟩ <;>
            simpa [Matrix.conjTranspose_apply] using
              (by first | exact congr_fun (congr_fun h a) b | exact h a b)]
        exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ measurableSet_eq_fun
          (Complex.continuous_conj.measurable.comp
            ((measurable_pi_apply a).comp (measurable_pi_apply b)))
          ((measurable_pi_apply b).comp (measurable_pi_apply a))
      have hschur_eq (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) (a : Fin N) :
          goeWignerSchurError M S_var z a = (twMinorRes₁ M ∅ z a a)⁻¹ + z +
            ∑ k : Fin N, (S_var a k : ℂ) * twMinorRes₁ M ∅ z k k := by
        have h1 := inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hMh S_var hz.ne' a
        simp only [twMinorRes_empty₁]; linear_combination -h1
      rw [show G_mat = {M | M.IsHermitian} ∩ ((⋂ a, ⋂ b, {M | ‖M a b‖ ≤ B}) ∩
          ((⋂ a, {M | ‖twMinorRes₁ M ∅ z a a - m‖ ≤ (4 * M₀)⁻¹}) ∩
          ((⋂ a, ⋂ b, {M | a ≠ b → ‖twMinorRes₁ M ∅ z a b‖ ≤ Ψ}) ∩
          (⋂ a, {M | ‖(twMinorRes₁ M ∅ z a a)⁻¹ + z +
            ∑ k, (S_var a k : ℂ) * twMinorRes₁ M ∅ z k k‖ ≤ Ψ})))) by
        ext M; simp only [G_mat, mem_inter_iff, mem_iInter, mem_ofPred_eq, twMinorRes_empty₁]
        exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun a ↦ by
            have := hschur_eq M h1 a; simp only [twMinorRes_empty₁] at this
            rw [← this]; exact h5 a⟩,
          fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun a ↦ by
            have := hschur_eq M h1 a; simp only [twMinorRes_empty₁] at this
            rw [this]; exact h5 a⟩⟩]
      refine hH_set.inter ((MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        measurableSet_le ((measurable_pi_apply b).comp (measurable_pi_apply a)).norm
          measurable_const).inter ((MeasurableSet.iInter fun a ↦
        measurableSet_le ((measurable_minorResolvent_apply ∅ z a a).sub measurable_const).norm
          measurable_const).inter ((MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ by
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab, not_false_eq_true, ne_eq, true_implies]
          exact measurableSet_le (measurable_minorResolvent_apply ∅ z a b).norm
            measurable_const).inter (MeasurableSet.iInter fun a ↦ measurableSet_le
        ((((measurable_minorResolvent_apply ∅ z a a).inv.add measurable_const).add
          (Finset.measurable_sum _ fun k _ ↦
            measurable_const.mul (measurable_minorResolvent_apply ∅ z k k))).norm)
        measurable_const))))
    have hG_bad_eq : {ω | H ω ∉ G_mat} = G_bad := by
      ext ω; simp only [G_mat, G_bad, mem_ofPred_eq]; constructor
      · intro h; by_contra hc; push Not at hc
        exact h ⟨hherm ω, hbound ω, hc.1, hc.2.1, hc.2.2⟩
      · rintro (⟨a, ha⟩ | ⟨a, b, hab, hlt⟩ | ⟨a, ha⟩) ⟨_, _, h1, h2, h3⟩
        · linarith [h1 a]
        · linarith [h2 a b hab]
        · linarith [h3 a]
    let rs : Fin (2 * p) → List (Fin N) := fun t ↦ (S.erase (I t)).toList
    have hexp_sum : 2 * p + S_sing.card ≤ ∑ t : Fin (2 * p), max 1 (U t).offDiag := by
      by_cases hstop : ∃ t : Fin (2 * p), 2 * p + 1 ≤ (U t).offDiag
      · obtain ⟨t₁, ht₁⟩ := hstop
        have hS_sing_le : S_sing.card ≤ 2 * p :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans hS_card
        have hsum_er : 2 * p - 1 ≤ ∑ t ∈ Finset.univ.erase t₁, max 1 (U t).offDiag :=
          ((by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one] :
            ∑ _t ∈ Finset.univ.erase t₁, 1 = 2 * p - 1).symm.trans_le
            (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _))
        rw [← Finset.add_sum_erase _ (fun t ↦ max 1 (U t).offDiag) (Finset.mem_univ t₁)]; omega
      · push Not at hstop
        have hcov : S_sing ⊆ Finset.univ.biUnion fun t : Fin (2 * p) ↦
            (rs t).toFinset.filter fun r ↦ (U t).hasActive r := by
          intro r hr; obtain ⟨t, ht_ne, ht_notInd⟩ := hkill r hr
          have hr_mem : r ∈ rs t := by
            dsimp only [rs]; rw [Finset.mem_toList]
            exact Finset.mem_erase.mpr ⟨ht_ne.symm, (Finset.mem_filter.mp hr).1⟩
          have hact : (U t).hasActive r := ((hU t).2.2.2.1 r hr_mem).elim
            (fun h1 ↦ absurd h1 (not_le.mpr (hstop t))) fun h2 ↦ h2.resolve_left ht_notInd
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr_mem, hact⟩⟩
        exact ((Nat.add_le_add (by simp : 2 * p ≤ ∑ _t : Fin (2 * p), 1)
          ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)).trans_eq (by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ Nat.add_comm _ _)).trans
          (Finset.sum_le_sum fun t _ ↦ (hU t).2.2.2.2.2)
    let fG : Fin (2 * p) → Matrix (Fin N) (Fin N) ℂ → ℂ :=
      fun t ↦ G_mat.indicator (fun M ↦ (U t).evalCentered S_var M z)
    let fB : Fin (2 * p) → Matrix (Fin N) (Fin N) ℂ → ℂ :=
      fun t ↦ G_matᶜ.indicator (fun M ↦ (U t).evalCentered S_var M z)
    let AG : Fin (2 * p) → Ω → ℂ := fun t ω ↦ σ t (flucRow H P (I t) (fG t) (H ω))
    let AB : Fin (2 * p) → Ω → ℂ := fun t ω ↦ σ t (flucRow H P (I t) (fB t) (H ω))
    have hsplit (t : Fin (2 * p)) (ω : Ω) :
        σ t (flucRow H P (I t) (fun M ↦ (U t).evalCentered S_var M z) (H ω)) = AG t ω + AB t ω := by
      have hsum_f : (fun M ↦ (U t).evalCentered S_var M z) = fun M ↦ fG t M + fB t M := by
        ext M; dsimp only [fG, fB]; by_cases hM : M ∈ G_mat <;> simp [hM]
      have hint_ind (S0 : Set (Matrix (Fin N) (Fin N) ℂ)) (hS0 : MeasurableSet S0) :
          Integrable (fun ω' ↦ S0.indicator (fun M ↦ (U t).evalCentered S_var M z)
            (insertRowCol (I t) (zeroRowsCols (H ω) {I t}) (fun a ↦ (H ω' a (I t)).re))) P :=
        Integrable.of_bound ((((U t).measurable_evalCentered S_var z).indicator hS0).comp
          ((measurable_insertRowCol (I t)).comp (measurable_const.prodMk
            (Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp
              (hmeas a (I t)))))).aestronglyMeasurable (D_det ^ (8 * p + 5))
          (ae_of_all P fun ω' ↦ by
            by_cases hM : insertRowCol (I t) (zeroRowsCols (H ω) {I t})
                (fun a ↦ (H ω' a (I t)).re) ∈ S0
            · rw [Set.indicator_of_mem hM]
              exact hdet_u t _ (hins_herm (I t) ω ω') (hins_bd (I t) ω ω')
            · rw [Set.indicator_of_notMem hM, norm_zero]; positivity)
      rw [hsum_f, flucRow_add (I t) (hint_ind G_mat hG_mat_m) (hint_ind G_matᶜ hG_mat_m.compl)]
      dsimp only [AG, AB, σ]; split_ifs <;> [rfl; exact star_add _ _]
    have hAG_bd (t : Fin (2 * p)) (ω : Ω) :
        ‖AG t ω‖ ≤ 2 * (2 * M₀ + 2) ^ (8 * p + 5) * (2 * Ψ) ^ max 1 (U t).offDiag := by
      have hsub_S : (U t).subset S := fun f hf ↦ ResAtom.subset_trans ((hU t).2.1 f hf)
        (fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.mem_toFinset.mp hx)))
      have h0_S : (U t).offDiag = 0 → (U t).sgn = 1 ∧
          ∃ T ⊆ S, ∃ i ∉ T, (U t).atoms = [.entry T i i] := fun h0 ↦ by
        obtain ⟨hs, T, hT, hiT, hat⟩ := (hU t).2.2.2.2.1 h0
        exact ⟨hs, T, hT.trans (fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_toList.mp
          (List.mem_toFinset.mp hx))), I t, hiT, hat⟩
      have hfG_bd (M : Matrix (Fin N) (Fin N) ℂ) :
          ‖fG t M‖ ≤ (2 * M₀ + 2) ^ (8 * p + 5) * (2 * Ψ) ^ max 1 (U t).offDiag := by
        dsimp only [fG]; by_cases hM : M ∈ G_mat
        · rw [Set.indicator_of_mem hM]
          exact resTerm_good_eval_le hS_nn hrow hvar hc₃_N hc₂_N hz hM₀ hm_lo hΨ_pos hΨ_hi _
            (hU t).1 (by have := (hU t).2.2.1; omega) S hS_card hsub_S h0_S M hM.1
            hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2
        · rw [Set.indicator_of_notMem hM, norm_zero]; positivity
      have h1 := norm_flucRow_le (P := P) (H := H) (f := fG t) (I t) (hfG_bd (H ω))
        (fun _ ↦ hfG_bd _)
      rw [mul_assoc]; dsimp only [AG, σ]; split_ifs <;> [exact h1; exact (norm_star _).trans_le h1]
    have hdet_ind (S0 : Set (Matrix (Fin N) (Fin N) ℂ)) (t : Fin (2 * p)) (ω : Ω) :
        ‖σ t (flucRow H P (I t) (S0.indicator fun M ↦ (U t).evalCentered S_var M z) (H ω))‖ ≤
          2 * D_det ^ (8 * p + 5) := by
      have hf_bd (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) (hMb : ∀ a b, ‖M a b‖ ≤ B) :
          ‖S0.indicator (fun A ↦ (U t).evalCentered S_var A z) M‖ ≤ D_det ^ (8 * p + 5) := by
        by_cases hM : M ∈ S0
        · rw [Set.indicator_of_mem hM]; exact hdet_u t M hMh hMb
        · rw [Set.indicator_of_notMem hM, norm_zero]; positivity
      have h1 := norm_flucRow_le (P := P) (H := H)
        (f := S0.indicator fun A ↦ (U t).evalCentered S_var A z) (I t)
        (hf_bd (H ω) (hherm ω) (hbound ω))
        (fun ω' ↦ hf_bd _ (hins_herm (I t) ω ω') (hins_bd (I t) ω ω'))
      dsimp only [σ]; split_ifs <;> [exact h1; exact (norm_star _).trans_le h1]
    have hL1_AB (t : Fin (2 * p)) : ∫ ω, ‖AB t ω‖ ∂P ≤ 2 * D_det ^ (8 * p + 5) * P.real G_bad := by
      have hAB_eq (ω : Ω) : ‖AB t ω‖ = ‖flucRow H P (I t) (fB t) (H ω)‖ := by
        dsimp only [AB, σ]; split_ifs <;> simp
      simp_rw [hAB_eq]
      have h1 := integral_norm_flucRow_le hW hreal (I t)
        (((U t).measurable_evalCentered S_var z).indicator hG_mat_m.compl)
        (C := D_det ^ (8 * p + 5)) fun ω ω' ↦ by
          by_cases hM : insertRowCol (I t) (zeroRowsCols (H ω) {I t})
              (fun a ↦ (H ω' a (I t)).re) ∈ G_matᶜ
          · rw [Set.indicator_of_mem hM]
            exact hdet_u t _ (hins_herm (I t) ω ω') (hins_bd (I t) ω ω')
          · rw [Set.indicator_of_notMem hM, norm_zero]; positivity
      have hGbad_m : MeasurableSet G_bad := hG_bad_eq ▸ hG_mat_m.compl.preimage hH_m
      have h2 : ∫ ω, ‖fB t (H ω)‖ ∂P ≤ D_det ^ (8 * p + 5) * P.real G_bad := by
        refine (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _)
          ((integrable_const _).indicator hGbad_m) (ae_of_all P fun ω ↦ ?_)).trans_eq (by
            rw [integral_indicator_const _ hGbad_m, smul_eq_mul, mul_comm])
        dsimp only [fB]; rw [← hG_bad_eq]; by_cases hM : H ω ∈ G_mat
        · rw [Set.indicator_of_notMem (by simp [hM]), Set.indicator_of_notMem (by simp [hM]),
            norm_zero]
        · rw [Set.indicator_of_mem (by simp [hM]), Set.indicator_of_mem (by simp [hM])]
          exact hdet_u t (H ω) (hherm ω) (hbound ω)
      linarith
    have hpt_bound (ω : Ω) : ‖∏ t : Fin (2 * p), (AG t ω + AB t ω)‖ ≤
        (2 * (2 * M₀ + 2) ^ (8 * p + 5)) ^ (2 * p) * (2 * Ψ) ^ (2 * p + S_sing.card) +
          (2 * D_det ^ (8 * p + 5)) ^ (2 * p - 1) * 2 ^ (2 * p) *
            ∑ t : Fin (2 * p), ‖AB t ω‖ := by
      rw [Finset.prod_add]; refine (norm_sum_le _ _).trans ?_
      rw [Finset.powerset_univ,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (2 * p))))]
      refine add_le_add ?_ ?_
      · simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, norm_prod]
        refine ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ hAG_bd t ω).trans_eq (by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum])).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h2Ψ_le1 hexp_sum)
            (by positivity))
      · have htermK (K : Finset (Fin (2 * p)))
            (hK : K ∈ (Finset.univ : Finset (Finset (Fin (2 * p)))).erase Finset.univ) :
            ‖(∏ t ∈ K, AG t ω) * ∏ t ∈ Finset.univ \ K, AB t ω‖ ≤
              (2 * D_det ^ (8 * p + 5)) ^ (2 * p - 1) * ∑ t : Fin (2 * p), ‖AB t ω‖ := by
          obtain ⟨t₀, ht₀⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
            (Finset.mem_erase.mp hK).1 (Finset.eq_univ_iff_forall.mpr fun x ↦
              hsub (Finset.mem_univ x))
          rw [norm_mul, norm_prod, norm_prod, ← Finset.mul_prod_erase _ _ ht₀]
          have h1 : ∏ t ∈ K, ‖AG t ω‖ ≤ (2 * D_det ^ (8 * p + 5)) ^ K.card :=
            (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦
              hdet_ind G_mat t ω).trans_eq (Finset.prod_const _)
          have h2 : ∏ t ∈ (Finset.univ \ K).erase t₀, ‖AB t ω‖ ≤
              (2 * D_det ^ (8 * p + 5)) ^ ((Finset.univ \ K).card - 1) :=
            (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦
              hdet_ind G_matᶜ t ω).trans_eq (by
                rw [Finset.prod_const, Finset.card_erase_of_mem ht₀])
          have hcard_sum : K.card + ((Finset.univ \ K).card - 1) = 2 * p - 1 := by
            have hc1 : K.card + (Finset.univ \ K).card = 2 * p := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
              have : K.card ≤ 2 * p := (Finset.card_le_univ K).trans_eq (Fintype.card_fin _)
              omega
            have := Finset.card_pos.mpr ⟨t₀, ht₀⟩; omega
          rw [show (∏ t ∈ K, ‖AG t ω‖) * (‖AB t₀ ω‖ * ∏ t ∈ (Finset.univ \ K).erase t₀, ‖AB t ω‖) =
            ((∏ t ∈ K, ‖AG t ω‖) * ∏ t ∈ (Finset.univ \ K).erase t₀, ‖AB t ω‖) * ‖AB t₀ ω‖ by ring]
          refine (mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (by positivity)) (Finset.single_le_sum (f := fun t : Fin (2 * p) ↦ ‖AB t ω‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ t₀)) (norm_nonneg _)
            (by positivity)).trans_eq (by rw [← pow_add, hcard_sum])
        refine (Finset.sum_le_sum htermK).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_K :
            (((Finset.univ : Finset (Finset (Fin (2 * p)))).erase Finset.univ).card : ℝ) ≤
            2 ^ (2 * p) := by
          exact_mod_cast (Finset.card_erase_le).trans (by
            rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin])
        exact (mul_le_mul_of_nonneg_right hcard_K (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq (by ring)
    have hint_AB (t : Fin (2 * p)) : Integrable (fun ω ↦ ‖AB t ω‖) P := by
      have hm : Measurable (fun ω ↦ AB t ω) := by
        have hb := (measurable_flucRow (P := P) hmeas (I t)
          (((U t).measurable_evalCentered S_var z).indicator hG_mat_m.compl)).comp hH_m
        dsimp only [AB, σ]; split_ifs <;>
          [exact hb; exact Complex.continuous_conj.measurable.comp hb]
      exact Integrable.of_bound hm.norm.aestronglyMeasurable (2 * D_det ^ (8 * p + 5))
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdet_ind G_matᶜ t ω)
    refine (norm_integral_le_integral_norm _).trans ?_; simp_rw [hsplit]
    refine (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _)
      ((integrable_const _).add ((integrable_finsetSum _ fun t _ ↦ hint_AB t).const_mul _))
      (ae_of_all P hpt_bound)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _)
      ((integrable_finsetSum _ fun t _ ↦ hint_AB t).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun t _ ↦ hint_AB t]
    refine add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * M₀ + 2) (8 * p + 5)]) _)
      (by positivity)) ?_
    have h2p_le : (2 * (p : ℝ)) ≤ 2 ^ (2 * p) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * p)).le
    have hsum_AB : (2 * D_det ^ (8 * p + 5)) ^ (2 * p - 1) * 2 ^ (2 * p) *
        ∑ t : Fin (2 * p), ∫ ω, ‖AB t ω‖ ∂P ≤ (2 * D_det ^ (8 * p + 5)) ^ (2 * p - 1) *
        2 ^ (2 * p) * ∑ _t : Fin (2 * p), (2 * D_det ^ (8 * p + 5) * P.real G_bad) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hL1_AB t) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (2 * D_det ^ (8 * p + 5)) ^ (2 * p - 1) * 2 ^ (2 * p) *
        ((2 * p : ℕ) * (2 * D_det ^ (8 * p + 5) * P.real G_bad)) =
        ((2 * p : ℕ) : ℝ) * (2 ^ (2 * p) * ((2 * D_det ^ (8 * p + 5)) ^ (2 * p - 1) *
          (2 * D_det ^ (8 * p + 5)))) * P.real G_bad by ring,
      ← pow_succ, show 2 * p - 1 + 1 = 2 * p by omega] at hsum_AB
    push_cast at hsum_AB
    refine hsum_AB.trans ((by gcongr : (2 * (p : ℝ)) *
      (2 ^ (2 * p) * (2 * D_det ^ (8 * p + 5)) ^ (2 * p)) * P.real G_bad ≤
      2 ^ (2 * p) * (2 ^ (2 * p) * (2 * D_det ^ (8 * p + 5)) ^ (2 * p)) * P.real G_bad).trans_eq
      (by rw [show (8 * D_det ^ (8 * p + 5)) ^ (2 * p) =
        2 ^ (2 * p) * (2 ^ (2 * p) * (2 * D_det ^ (8 * p + 5)) ^ (2 * p)) by
        rw [← mul_pow, ← mul_pow]; congr 1; ring]))
private lemma fluctuation_averaging_tuple_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B M₀ Ψ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    {z : ℂ} (hz : 0 < z.im) {p : ℕ} (hp : 1 ≤ p) (hM₀ : 1 ≤ M₀)
    (hm_lo : M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    (hΨ_pos : 0 < Ψ) (hΨ_hi : Ψ ≤ (16 * ((p : ℝ) + 2) * M₀)⁻¹)
    (hc₃_N : c₃ / (N : ℝ) ≤ 1) (hc₂_N : (2 * (p : ℝ) + 1) * (c₂ / (N : ℝ)) ≤ Ψ)
    (I : Fin (2 * p) → Fin N) :
    let D_det := 2 + z.im⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im
    let S := Finset.univ.image I
    let S_sing := S.filter fun r ↦ (Finset.univ.filter fun t ↦ I t = r).card = 1
    let σ : Fin (2 * p) → ℂ → ℂ := fun t x ↦ if t.val < p then x else star x
    ‖∫ ω, ∏ t : Fin (2 * p),
        σ t (flucRow H P (I t) (fun M ↦ (M - z • 1)⁻¹ (I t) (I t)) (H ω)) ∂P‖ ≤
      (8 * (p : ℝ) + 6) ^ (4 * p ^ 2) *
        ((4 * (2 * M₀ + 2) ^ (8 * p + 5)) ^ (2 * p) * (2 * Ψ) ^ (2 * p + S_sing.card) +
          (8 * D_det ^ (8 * p + 5)) ^ (2 * p) * P.real (flucBadSet H P z M₀ Ψ)) := by
  intro D_det S S_sing σ
  set S_var : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hS_nn (a b : Fin N) : 0 ≤ S_var a b := integral_nonneg fun _ ↦ sq_nonneg _
  have hD_ge1 : 1 ≤ D_det := by
    dsimp only [D_det]
    linarith [inv_nonneg.mpr hz.le, norm_nonneg z, show 0 ≤ (N : ℝ) * B ^ 2 / z.im by positivity]
  have hH_m : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a b
  have hins_herm := isHermitian_insertRowCol_zeroRowsCols hherm
  have hins_bd := norm_insertRowCol_zeroRowsCols_le hB hbound
  have hS_card : S.card ≤ 2 * p := Finset.card_image_le.trans (by simp)
  let rs : Fin (2 * p) → List (Fin N) := fun t ↦ (S.erase (I t)).toList
  have hrs_len (t : Fin (2 * p)) : (rs t).length ≤ 2 * p :=
    (Finset.length_toList _).le.trans (Finset.card_erase_le.trans hS_card)
  let out : Fin (2 * p) → List (ResTerm N) := fun t ↦
    expandOverList (2 * p + 1) (rs t) [{ sgn := 1, atoms := [.entry ∅ (I t) (I t)] }]
  have hout_inv (t : Fin (2 * p)) :=
    expandOverList_invariants (2 * p + 1) (I t) (rs t) (by simp [rs])
  have h0len (t : Fin (2 * p)) (j : Fin (out t).length) (h0 : ((out t)[j]).offDiag = 0) :
      ((out t)[j]).atoms.length = 1 := by
    obtain ⟨_, _, _, _, hat⟩ := ((hout_inv t).2 ((out t)[j]) (List.getElem_mem _)).2.2.2.2.1 h0
    rw [hat]; rfl
  have hq_exp (t : Fin (2 * p)) (ω : Ω) :
      σ t (flucRow H P (I t) (fun M ↦ (M - z • 1)⁻¹ (I t) (I t)) (H ω)) =
        ∑ j : Fin (out t).length,
          σ t (flucRow H P (I t) (fun M ↦ ((out t)[j]).evalCentered S_var M z) (H ω)) := by
    have hsum_eval (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) :
        (M - z • 1)⁻¹ (I t) (I t) = ∑ j : Fin (out t).length, ((out t)[j]).eval M z := by
      have h1 := sum_eval_expandOverList hMh hz.ne' (2 * p + 1) (rs t)
        [{ sgn := 1, atoms := [.entry ∅ (I t) (I t)] }]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ResTerm.eval, ResAtom.eval, List.prod_cons, List.prod_nil, mul_one, one_mul,
        twMinorRes_empty₁] at h1
      rw [← h1, ← Fin.sum_univ_getElem (l := (out t).map (ResTerm.eval M z))]
      exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun _ ↦ by simp
    have hint_term (j : Fin (out t).length) :
        Integrable (fun ω' ↦ ((out t)[j]).eval
          (insertRowCol (I t) (zeroRowsCols (H ω) {I t}) (fun a ↦ (H ω' a (I t)).re)) z) P := by
      have hj_inv := (hout_inv t).2 ((out t)[j]) (List.getElem_mem _)
      exact Integrable.of_bound ((((out t)[j]).measurable_eval z).comp
        ((measurable_insertRowCol (I t)).comp (measurable_const.prodMk (Measurable.of_eval fun a ↦
          Complex.continuous_re.measurable.comp (hmeas a (I t)))))).aestronglyMeasurable
        (D_det ^ (8 * p + 5)) (ae_of_all P fun ω' ↦ (resTerm_det_raw_le hB hz _ hj_inv.1 _
          (hins_herm (I t) ω ω') (hins_bd (I t) ω ω')).trans (pow_le_pow_right₀ hD_ge1 (by omega)))
    have hfluc_eq : flucRow H P (I t) (fun M ↦ (M - z • 1)⁻¹ (I t) (I t)) (H ω) =
        ∑ j : Fin (out t).length,
          flucRow H P (I t) (fun M ↦ ((out t)[j]).evalCentered S_var M z) (H ω) := by
      rw [flucRow_def, goeCondExpR_def, hsum_eval (H ω) (hherm ω)]
      simp_rw [fun ω' ↦ hsum_eval _ (hins_herm (I t) ω ω')]
      rw [integral_finsetSum _ fun j _ ↦ hint_term j, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [flucRow_def, goeCondExpR_def]; dsimp only [ResTerm.evalCentered]; split_ifs with h0
      · obtain ⟨_, T, _, _, hat⟩ :=
          ((hout_inv t).2 ((out t)[j]) (List.getElem_mem _)).2.2.2.2.1 h0
        simp only [hat]
        have hconst (ω' : Ω) : minorDiagApprox S_var (insertRowCol (I t)
            (zeroRowsCols (H ω) {I t}) (fun a ↦ (H ω' a (I t)).re)) T z (I t) =
            minorDiagApprox S_var (H ω) T z (I t) :=
          minorDiagApprox_eq_of_zeroRowsCols_eq S_var (Finset.mem_insert_self _ _) (by
            ext a b; simp only [zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
            split_ifs <;> tauto) z
        simp_rw [hconst]
        rw [integral_sub (hint_term j) (integrable_const _), integral_const, probReal_univ,
          one_smul]; ring
      · rfl
    rw [hfluc_eq]; dsimp only [σ]; split_ifs <;> simp
  simp_rw [hq_exp, Fintype.prod_sum]
  have hint_branch (J : ∀ t : Fin (2 * p), Fin (out t).length) :
      Integrable (fun ω ↦ ∏ t : Fin (2 * p),
        σ t (flucRow H P (I t) (fun M ↦ ((out t)[J t]).evalCentered S_var M z) (H ω))) P := by
    have hm (t : Fin (2 * p)) : Measurable (fun ω ↦
        σ t (flucRow H P (I t) (fun M ↦ ((out t)[J t]).evalCentered S_var M z) (H ω))) := by
      have hb := (measurable_flucRow (P := P) hmeas (I t)
        (((out t)[J t]).measurable_evalCentered S_var z)).comp hH_m
      dsimp only [σ]; split_ifs <;> [exact hb; exact Complex.continuous_conj.measurable.comp hb]
    refine Integrable.of_bound
      (Finset.measurable_prod Finset.univ fun t _ ↦ hm t).aestronglyMeasurable
      ((2 * D_det ^ (8 * p + 5)) ^ (2 * p)) (ae_of_all P fun ω ↦ ?_)
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hj_inv := (hout_inv t).2 ((out t)[J t]) (List.getElem_mem _)
    have hbd := norm_flucRow_le (P := P) (H := H)
      (f := fun M ↦ ((out t)[J t]).evalCentered S_var M z) (I t)
      (resTerm_det_eval_le p hS_nn hB hz _ hj_inv.1 (by omega) (h0len t (J t)) (H ω) (hherm ω)
        (hbound ω))
      (fun ω' ↦ resTerm_det_eval_le p hS_nn hB hz _ hj_inv.1 (by omega) (h0len t (J t)) _
        (hins_herm (I t) ω ω') (hins_bd (I t) ω ω'))
    dsimp only [σ]; split_ifs <;> [exact hbd; exact (norm_star _).trans_le hbd]
  rw [integral_finsetSum _ fun J _ ↦ hint_branch J]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ ↦
    fluctuation_averaging_branch_le hW hreal hB hbound hz hp hM₀ hm_lo hΨ_pos hΨ_hi hc₃_N hc₂_N I
      (fun t ↦ (out t)[J t]) (fun t ↦ (hout_inv t).2 _ (List.getElem_mem _)))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
  simp only [Fintype.card_fin]
  have hcard_J : ((∏ t : Fin (2 * p), (out t).length : ℕ) : ℝ) ≤
      (8 * (p : ℝ) + 6) ^ (4 * p ^ 2) := by
    have hnat : ∏ t : Fin (2 * p), (out t).length ≤ (8 * p + 6) ^ (4 * p ^ 2) :=
      (Finset.prod_le_prod (f := fun t ↦ (out t).length)
        (g := fun _ ↦ (8 * p + 6) ^ (2 * p)) fun t _ ↦ ((hout_inv t).1).trans (by
          rw [show 4 * (2 * p + 1) + 2 = 8 * p + 6 by omega]
          exact Nat.pow_le_pow_right (by omega) (hrs_len t))).trans_eq (by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]; congr 1; ring)
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hcard_J (by positivity)
/-- **EKYY `2p`-th moment Fluctuation Averaging bound** (sharp off-diagonal/Schur form) for bounded
real symmetric asymptotic Wigner matrices: with only the weak diagonal bound `(4 * M₀)⁻¹` and the
sharp off-diagonal / Schur control parameter `Ψ`,
`∫ ω, ‖(N : ℂ)⁻¹ * ∑ i, Q_i(G_{ii})(H ω)‖ ^ (2 * p) ∂P` is bounded by an explicit multiple of
`(2 * Ψ) ^ (4 * p)` plus an explicit deterministic multiple of `P.real G_bad`. -/
theorem fluctuation_averaging_Q_moment_offDiag {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B M₀ Ψ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    {z : ℂ} (hz : 0 < z.im) {p : ℕ} (hp : 1 ≤ p)
    (hM₀ : 1 ≤ M₀) (hm_lo : M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    (hΨ_lo : (Real.sqrt (N : ℝ))⁻¹ ≤ Ψ) (hΨ_hi : Ψ ≤ (16 * ((p : ℝ) + 2) * M₀)⁻¹)
    (hc₃_N : c₃ / (N : ℝ) ≤ 1) (hc₂_N : (2 * (p : ℝ) + 1) * (c₂ / (N : ℝ)) ≤ Ψ) :
    let m := resolventTransform (semicircleReal 0 1) z
    let S_var : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
    let D_det := 2 + z.im⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im
    let G_bad : Set Ω := {ω | (∃ a : Fin N, (4 * M₀)⁻¹ < ‖(H ω - z • 1)⁻¹ a a - m‖) ∨
      (∃ a b : Fin N, a ≠ b ∧ Ψ < ‖(H ω - z • 1)⁻¹ a b‖) ∨
      (∃ a : Fin N, Ψ < ‖goeWignerSchurError (H ω) S_var z a‖)}
    ∫ ω, ‖((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ ^ (2 * p) ∂P ≤
      ((2 * (p : ℝ)) ^ (2 * p + 1) * (8 * (p : ℝ) + 6) ^ (4 * p ^ 2) *
        (4 * (2 * M₀ + 2) ^ (8 * p + 5)) ^ (2 * p)) * (2 * Ψ) ^ (4 * p) +
      ((2 * (p : ℝ)) ^ (2 * p + 1) * (8 * (p : ℝ) + 6) ^ (4 * p ^ 2) *
        (8 * D_det ^ (8 * p + 5)) ^ (2 * p)) * P.real G_bad := by
  intro m S_var D_det G_bad
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (by positivity) hΨ_lo
  have h2Ψ_le1 : 2 * Ψ ≤ 1 := by
    have h1 := hΨ_hi.trans (inv_anti₀ (by norm_num) (by nlinarith : (2 : ℝ) ≤ 16 * (p + 2) * M₀))
    linarith
  have hH_m : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a b
  have hins_herm := isHermitian_insertRowCol_zeroRowsCols hherm
  let q : Fin N → Ω → ℂ := fun i ω ↦ flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)
  let σ : Fin (2 * p) → ℂ → ℂ := fun t x ↦ if t.val < p then x else star x
  have hpow_eq (ω : Ω) : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, q i ω‖ ^ (2 * p) =
      ((N : ℝ) ^ (2 * p))⁻¹ *
        (∑ I : Fin (2 * p) → Fin N, ∏ t : Fin (2 * p), σ t (q (I t) ω)).re := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]; congr 1
    set s := ∑ i : Fin N, q i ω
    have hnorm2 : ((‖s‖ ^ (2 * p) : ℝ) : ℂ) = s ^ p * (star s) ^ p := by
      rw [pow_mul, ← Complex.normSq_eq_norm_sq, ofReal_pow, ← Complex.mul_conj, mul_pow,
        Complex.star_def]
    have hprod_eq : s ^ p * (star s) ^ p =
        ∑ I : Fin (2 * p) → Fin N, ∏ t : Fin (2 * p), σ t (q (I t) ω) := by
      rw [← Fintype.prod_sum fun t i ↦ σ t (q i ω),
        show (Finset.univ : Finset (Fin (2 * p))) =
          (Finset.univ.filter fun t : Fin (2 * p) ↦ t.val < p) ∪
          (Finset.univ.filter fun t : Fin (2 * p) ↦ ¬ t.val < p) by ext t; simp; omega,
        Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      have hc1 : (Finset.univ.filter fun t : Fin (2 * p) ↦ t.val < p).card = p := by
        rw [show (Finset.univ.filter fun t : Fin (2 * p) ↦ t.val < p) =
            Finset.univ.image (Fin.castLE (by omega : p ≤ 2 * p)) by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ht ↦ ⟨⟨t.val, ht⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩,
          Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
          Fintype.card_fin]
      have hc2 : (Finset.univ.filter fun t : Fin (2 * p) ↦ ¬ t.val < p).card = p := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * p)))) (p := fun t : Fin (2 * p) ↦ t.val < p)
        rw [hc1, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [Finset.prod_congr (g := fun _ ↦ s) rfl fun t ht ↦ by
          simp only [Finset.mem_filter] at ht; simp only [σ, ht.2, ite_true, s],
        Finset.prod_const, hc1, Finset.prod_congr (g := fun _ ↦ star s) rfl fun t ht ↦ by
          simp only [Finset.mem_filter] at ht; simp only [σ, ht.2, ite_false, s, star_sum],
        Finset.prod_const, hc2]
    simpa only [ofReal_re] using congr_arg Complex.re (hnorm2.trans hprod_eq)
  have hint_I (I : Fin (2 * p) → Fin N) :
      Integrable (fun ω ↦ ∏ t : Fin (2 * p), σ t (q (I t) ω)) P := by
    have hm (t : Fin (2 * p)) : Measurable (fun ω ↦ σ t (q (I t) ω)) := by
      have hb := (measurable_flucRow (P := P) hmeas (I t) (by
        simpa only [twMinorRes_empty₁] using
          measurable_minorResolvent_apply ∅ z (I t) (I t))).comp hH_m
      dsimp only [σ]; split_ifs <;> [exact hb; exact Complex.continuous_conj.measurable.comp hb]
    refine Integrable.of_bound
      (Finset.measurable_prod Finset.univ fun t _ ↦ hm t).aestronglyMeasurable
      ((2 * z.im⁻¹) ^ (2 * p)) (ae_of_all P fun ω ↦ ?_)
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have h1 := norm_flucRow_le (P := P) (H := H) (f := fun M ↦ (M - z • 1)⁻¹ (I t) (I t)) (I t)
      (by simpa [twMinorRes_empty₁] using norm_minorResolvent_le (hherm ω) ∅ hz (I t) (I t))
      (fun ω' ↦ by simpa [twMinorRes_empty₁] using
        norm_minorResolvent_le (hins_herm (I t) ω ω') ∅ hz (I t) (I t))
    dsimp only [σ, q]; split_ifs <;> [exact h1; exact (norm_star _).trans_le h1]
  change ∫ ω, ‖((N : ℂ)⁻¹) * ∑ i : Fin N, q i ω‖ ^ (2 * p) ∂P ≤ _
  simp_rw [hpow_eq]
  rw [integral_const_mul, show (∫ ω, (∑ I : Fin (2 * p) → Fin N,
      ∏ t : Fin (2 * p), σ t (q (I t) ω)).re ∂P) = (∫ ω, ∑ I : Fin (2 * p) → Fin N,
      ∏ t : Fin (2 * p), σ t (q (I t) ω) ∂P).re from
    Complex.reCLM.integral_comp_comm (integrable_finsetSum _ fun I _ ↦ hint_I I),
    integral_finsetSum _ fun I _ ↦ hint_I I]
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_sum_le _ _))
    (by positivity)).trans ?_
  have hpart : ∀ I ∈ (Finset.univ : Finset (Fin (2 * p) → Fin N)),
      (Finset.univ.image I).card ∈ Finset.Icc 1 (2 * p) := fun I _ ↦
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨I ⟨0, by omega⟩,
      Finset.mem_image_of_mem I (Finset.mem_univ _)⟩, Finset.card_image_le.trans (by simp)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hpart, Finset.mul_sum]
  set A1 := (4 * (2 * M₀ + 2) ^ (8 * p + 5)) ^ (2 * p)
  set A2 := (8 * D_det ^ (8 * p + 5)) ^ (2 * p)
  set C1 := (8 * (p : ℝ) + 6) ^ (4 * p ^ 2)
  have hfib (k : ℕ) (hk : k ∈ Finset.Icc 1 (2 * p)) :
      ((N : ℝ) ^ (2 * p))⁻¹ *
        ∑ I ∈ Finset.univ.filter (fun I : Fin (2 * p) → Fin N ↦ (Finset.univ.image I).card = k),
          ‖∫ ω, ∏ t : Fin (2 * p), σ t (q (I t) ω) ∂P‖ ≤
        (2 * (p : ℝ)) ^ (2 * p) * C1 * (A1 * (2 * Ψ) ^ (4 * p) + A2 * P.real G_bad) := by
    have hk_le : k ≤ 2 * p := (Finset.mem_Icc.mp hk).2
    have hterm_I (I : Fin (2 * p) → Fin N) (hI : (Finset.univ.image I).card = k) :
        ((N : ℝ) ^ (2 * p))⁻¹ * ‖∫ ω, ∏ t : Fin (2 * p), σ t (q (I t) ω) ∂P‖ ≤
          ((N : ℝ) ^ k)⁻¹ * C1 * (A1 * (2 * Ψ) ^ (4 * p) + A2 * P.real G_bad) := by
      let S := Finset.univ.image I
      let S_sing := S.filter fun r ↦ (Finset.univ.filter fun t ↦ I t = r).card = 1
      have hsing_ge : 2 * k - 2 * p ≤ S_sing.card := by
        have hsum_mult : ∑ r ∈ S, (Finset.univ.filter fun t ↦ I t = r).card = 2 * p := by
          rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
            hab (h1.symm.trans h2)), show S.biUnion (fun r ↦ Finset.univ.filter fun t ↦ I t = r) =
            Finset.univ by ext t; simp [S], Finset.card_univ, Fintype.card_fin]
        have hsub_S : S_sing ⊆ S := Finset.filter_subset _ S
        have hsplit_S : ∑ r ∈ S, (Finset.univ.filter fun t ↦ I t = r).card =
            S_sing.card + ∑ r ∈ S \ S_sing, (Finset.univ.filter fun t ↦ I t = r).card := by
          nth_rw 1 [← Finset.union_sdiff_of_subset hsub_S]
          rw [Finset.sum_union Finset.disjoint_sdiff,
            Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2, Finset.sum_const,
            smul_eq_mul, mul_one]
        have h2 : 2 * (S \ S_sing).card ≤
            ∑ r ∈ S \ S_sing, (Finset.univ.filter fun t : Fin (2 * p) ↦ I t = r).card := by
          rw [show 2 * (S \ S_sing).card = ∑ _r ∈ S \ S_sing, 2 by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]]
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrS : r ∈ S := (Finset.mem_sdiff.mp hr).1
          have hne1 : (Finset.univ.filter fun t : Fin (2 * p) ↦ I t = r).card ≠ 1 := fun h1' ↦
            (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hrS, h1'⟩)
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hrS
          have hpos : 1 ≤ (Finset.univ.filter fun s : Fin (2 * p) ↦ I s = I t).card :=
            Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩; omega
        have hc_sdiff : S_sing.card + (S \ S_sing).card = k := by
          rw [← hI, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hsub_S]
        omega
      have hN_split : ((N : ℝ) ^ (2 * p))⁻¹ = ((N : ℝ) ^ k)⁻¹ * ((N : ℝ) ^ (2 * p - k))⁻¹ := by
        rw [← mul_inv, ← pow_add, show k + (2 * p - k) = 2 * p by omega]
      have hinvN_le1 : ((N : ℝ) ^ (2 * p - k))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.mpr hN))
      have hpow_Ψ : ((N : ℝ) ^ (2 * p - k))⁻¹ * (2 * Ψ) ^ (2 * p + S_sing.card) ≤
          (2 * Ψ) ^ (4 * p) := by
        rw [show ((N : ℝ) ^ (2 * p - k))⁻¹ = ((Real.sqrt (N : ℝ))⁻¹) ^ (4 * p - 2 * k) by
          rw [show 4 * p - 2 * k = 2 * (2 * p - k) by omega, pow_mul, inv_pow,
            Real.sq_sqrt hNpos.le, inv_pow]]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (hΨ_lo.trans (by linarith : Ψ ≤ 2 * Ψ)) (4 * p - 2 * k)) (by positivity)).trans_eq
          (pow_add _ _ _).symm).trans (pow_le_pow_of_le_one (by positivity) h2Ψ_le1 (by omega))
      refine (mul_le_mul_of_nonneg_left (fluctuation_averaging_tuple_le hW hreal hB hbound hz hp
        hM₀ hm_lo hΨ_pos hΨ_hi hc₃_N hc₂_N I) (by positivity)).trans ?_
      rw [hN_split, mul_add, mul_add, mul_add]; refine add_le_add ?_ ?_
      · rw [show ((N : ℝ) ^ k)⁻¹ * ((N : ℝ) ^ (2 * p - k))⁻¹ *
          (C1 * (A1 * (2 * Ψ) ^ (2 * p + S_sing.card))) = ((N : ℝ) ^ k)⁻¹ * C1 * A1 *
          (((N : ℝ) ^ (2 * p - k))⁻¹ * (2 * Ψ) ^ (2 * p + S_sing.card)) by ring]
        exact (mul_le_mul_of_nonneg_left hpow_Ψ (by positivity)).trans_eq (by ring)
      · rw [show ((N : ℝ) ^ k)⁻¹ * ((N : ℝ) ^ (2 * p - k))⁻¹ * (C1 * (A2 * P.real G_bad)) =
          ((N : ℝ) ^ (2 * p - k))⁻¹ * (((N : ℝ) ^ k)⁻¹ * C1 * (A2 * P.real G_bad)) by ring]
        exact (mul_le_mul_of_nonneg_right hinvN_le1 (by positivity)).trans_eq (by ring)
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun I hI ↦
      hterm_I I (Finset.mem_filter.mp hI).2).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_tuples_image_eq_le N p k :
      ((Finset.univ.filter fun I : Fin (2 * p) → Fin N ↦ (Finset.univ.image I).card = k).card : ℝ) ≤
        (N : ℝ) ^ k * (2 * (p : ℝ)) ^ (2 * p)) (by positivity)).trans_eq
      (by field_simp [(pow_pos hNpos k).ne'])
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, show 2 * p + 1 - 1 = 2 * p by omega, nsmul_eq_mul]
  push_cast; rw [pow_succ']; ring_nf; rfl
end ProbabilityTheory
end
