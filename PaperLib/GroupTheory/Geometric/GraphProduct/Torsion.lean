module

public import PaperLib.GroupTheory.Geometric.GraphProduct.Parabolic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Group.Pi.Torsion

/-!
# Clique Conjugacy of Finite-Order Elements and Torsion-Freeness of Graph Products

For a simple graph `Γ : SimpleGraph V` and vertex groups `G : V → Type*`, this module proves that
every element of finite order in `GraphProduct Γ G` is conjugate into the parabolic subgroup of a
finite clique of `Γ`, deduces the exact torsion-freeness criterion `IsMulTorsionFree (GraphProduct Γ
G) ↔ ∀ v, IsMulTorsionFree (G v)`, registers the `IsMulTorsionFree` instance, and records explicit
`Fin 2` witnesses separating reducedness over `⊥` vs `⊤` and torsion-freeness over `ℤ` vs `ZMod 2`.

## Main declarations
- `SimpleGraph.GraphProduct.exists_isConj_mem_parabolicSubgroup_of_isOfFinOrder`,
  `SimpleGraph.GraphProduct.exists_isConj_induceHom_of_isOfFinOrder`
- `SimpleGraph.GraphProduct.isMulTorsionFree_iff`,
  `SimpleGraph.GraphProduct.instIsMulTorsionFree`
- `SimpleGraph.GraphProduct.exists_nontrivial_isReducedWord_fin2`,
  `SimpleGraph.GraphProduct.exists_nontrivial_not_isReducedWord_fin2`,
  `SimpleGraph.GraphProduct.isMulTorsionFree_witness_fin2`
-/

public section

namespace SimpleGraph

namespace GraphProduct

section Torsion

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

private lemma shuffleEquiv_filter_partition (W : List (Syllable G)) (p : Syllable G → Bool)
    (hadj : ∀ s ∈ W, ∀ t ∈ W, p s = true → p t = false → Γ.Adj s.1 t.1) :
    ShuffleEquiv Γ W (W.filter p ++ W.filter (fun s ↦ !p s)) := by
  induction W with
  | nil => exact .refl []
  | cons a W ih =>
    have hsub := ih fun s hs t ht ↦ hadj s (List.mem_cons_of_mem a hs) t (List.mem_cons_of_mem a ht)
    cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.cons_append]
    · exact (hsub.cons a).trans (shuffleEquiv_cons_append_of_adj a _ fun b hb ↦ by
        rw [List.mem_filter] at hb
        exact (hadj b (List.mem_cons_of_mem a hb.1) a List.mem_cons_self hb.2 hpa).symm)
    · exact hsub.cons a

private lemma commute_evalWord_of_adj_all {W₁ W₂ : List (Syllable G)}
    (hadj : ∀ s ∈ W₁, ∀ t ∈ W₂, Γ.Adj s.1 t.1) : Commute (evalWord Γ W₁) (evalWord Γ W₂) := by
  induction W₁ with
  | nil => simp
  | cons s W₁ ih₁ =>
    rw [evalWord_cons]
    refine Commute.mul_left ?_ (ih₁ fun a ha t ht ↦ hadj a (List.mem_cons_of_mem s ha) t ht)
    clear ih₁; induction W₂ with
    | nil => simp
    | cons t W₂ ih₂ =>
      rw [evalWord_cons]
      exact Commute.mul_right (commute_of_adj (hadj s List.mem_cons_self t List.mem_cons_self) _ _)
        (ih₂ fun a ha b hb ↦ hadj a ha b (List.mem_cons_of_mem t hb))

private lemma nodup_fst_of_isReducedWord_clique {W : List (Syllable G)} (hred : IsReducedWord Γ W)
    (hclique : ∀ s ∈ W, ∀ t ∈ W, s.1 ≠ t.1 → Γ.Adj s.1 t.1) : (W.map Sigma.fst).Nodup := by
  induction W with
  | nil => simp
  | cons s L ih =>
    have hL_nodup := ih hred.tail fun a ha b hb ↦ hclique a (List.mem_cons_of_mem s ha) b
      (List.mem_cons_of_mem s hb)
    rw [List.map_cons, List.nodup_cons]; refine ⟨fun hmem ↦ ?_, hL_nodup⟩
    obtain ⟨t, htL, htv⟩ := List.mem_map.mp hmem
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp htL
    obtain ⟨k, hk0, hkj, hnotadj⟩ := (isReducedWord_def Γ _).mp hred ⟨0, by simp⟩
      ⟨idx + 1, Nat.succ_lt_succ hidx⟩ (Nat.succ_pos _) (by simp [htv])
    cases k using Fin.cases with
    | zero => exact Nat.lt_irrefl 0 hk0
    | succ k' =>
      have hk'_lt : k'.val < idx := Nat.lt_of_succ_lt_succ hkj
      have hne_v : (L[k'.val]).1 ≠ (L[idx]).1 := fun hv_eq ↦ by
        let i₁ : Fin (L.map Sigma.fst).length := ⟨k'.val, by simp [k'.isLt]⟩
        let i₂ : Fin (L.map Sigma.fst).length := ⟨idx, by simp [hidx]⟩
        have hi_eq : i₁ = i₂ := (List.nodup_iff_injective_get.mp hL_nodup) (by
          simpa [i₁, i₂] using hv_eq)
        exact (ne_of_lt hk'_lt) (Fin.mk.inj hi_eq)
      have hadj := hclique s List.mem_cons_self L[k'.val]
        (List.mem_cons_of_mem s (List.getElem_mem k'.isLt)) (htv ▸ hne_v.symm)
      exact hnotadj (by simpa using hadj)

private lemma exists_pow_word_of_nodup_clique (W : List (Syllable G)) (m : ℕ)
    (hnodup : (W.map Sigma.fst).Nodup) (hclique : ∀ s ∈ W, ∀ t ∈ W, s.1 ≠ t.1 → Γ.Adj s.1 t.1) :
    ∃ W' : List (Syllable G), (W'.map Sigma.fst).Nodup ∧ (∀ s ∈ W', s.1 ∈ W.map Sigma.fst) ∧
      evalWord Γ W' = evalWord Γ W ^ m := by
  classical
  induction W with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons s L ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup; rcases hnodup with ⟨hs_notMem, hL_nodup⟩
    have hcomm : Commute (of Γ G s.1 s.2.val) (evalWord Γ L) := by
      simpa using commute_evalWord_of_adj_all (Γ := Γ) (W₁ := [s]) (W₂ := L) fun a ha t ht ↦ by
        rw [List.mem_singleton.mp ha]
        exact hclique s List.mem_cons_self t (List.mem_cons_of_mem s ht) fun heq ↦ hs_notMem (heq ▸
          List.mem_map_of_mem (f := Sigma.fst) ht)
    obtain ⟨L', hL'_nodup, hL'_sub, hL'_eval⟩ := ih hL_nodup fun a ha b hb ↦ hclique a
      (List.mem_cons_of_mem s ha) b (List.mem_cons_of_mem s hb)
    have hpow_eq : evalWord Γ (s :: L) ^ m = of Γ G s.1 (s.2.val ^ m) * evalWord Γ L' := by
      rw [evalWord_cons, hcomm.mul_pow, ← map_pow, hL'_eval]
    if hxm : s.2.val ^ m = 1 then
      exact ⟨L', hL'_nodup, fun t ht ↦ List.mem_cons_of_mem s.1 (hL'_sub t ht), by
        rw [hpow_eq, hxm, map_one, one_mul]⟩
    else
      refine ⟨⟨s.1, ⟨s.2.val ^ m, hxm⟩⟩ :: L', List.nodup_cons.mpr ⟨fun hmem ↦ hs_notMem ?_,
        hL'_nodup⟩, fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ List.mem_cons_self)
        (fun h ↦ List.mem_cons_of_mem s.1 (hL'_sub t h)), by rw [evalWord_cons, hpow_eq]⟩
      obtain ⟨t, ht, htv⟩ := List.mem_map.mp hmem; exact htv ▸ hL'_sub t ht

private lemma isReducedWord_append_of_nodup_disjoint {W₁ W₂ : List (Syllable G)}
    (hnodup : (W₁.map Sigma.fst).Nodup) (hred₂ : IsReducedWord Γ W₂)
    (hdisj : ∀ s ∈ W₁, ∀ t ∈ W₂, s.1 ≠ t.1) : IsReducedWord Γ (W₁ ++ W₂) := by
  rw [isReducedWord_def] at hred₂ ⊢
  intro i j hij hv
  if hi : i.val < W₁.length then
    have hgi : (W₁ ++ W₂)[i] = W₁[i.val] := List.getElem_append_left hi
    if hj : j.val < W₁.length then
      let i₁ : Fin (W₁.map Sigma.fst).length := ⟨i.val, by simp [hi]⟩
      let j₁ : Fin (W₁.map Sigma.fst).length := ⟨j.val, by simp [hj]⟩
      have heq_idx : i₁ = j₁ := (List.nodup_iff_injective_get.mp hnodup) (by
        simpa [i₁, j₁, hgi, List.getElem_append_left hj] using hv)
      exact ((ne_of_lt hij) (Fin.ext (Fin.mk.inj heq_idx))).elim
    else
      have hj_ge := Nat.le_of_not_lt hj
      have hj_sub : j.val - W₁.length < W₂.length := by have := j.isLt; simp at this; omega
      exact (hdisj W₁[i.val] (List.getElem_mem hi) W₂[j.val - W₁.length]
        (List.getElem_mem hj_sub) (by simpa [hgi, List.getElem_append_right hj_ge] using hv)).elim
  else
    have hi_ge := Nat.le_of_not_lt hi; have hj_ge := hi_ge.trans hij.le
    have hi_sub : i.val - W₁.length < W₂.length := by have := i.isLt; simp at this; omega
    have hj_sub : j.val - W₁.length < W₂.length := by have := j.isLt; simp at this; omega
    have hgi : (W₁ ++ W₂)[i] = W₂[i.val - W₁.length] := List.getElem_append_right hi_ge
    obtain ⟨k₂, hik₂, hkj₂, hnotadj⟩ :=
      hred₂ ⟨i.val - W₁.length, hi_sub⟩ ⟨j.val - W₁.length, hj_sub⟩
        (by change i.val - W₁.length < j.val - W₁.length; omega)
        (by simpa [hgi, List.getElem_append_right hj_ge] using hv)
    have hgk : (W₁ ++ W₂)[W₁.length + k₂.val]'(by simp [k₂.isLt]) = W₂[k₂] := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    refine ⟨⟨W₁.length + k₂.val, by simp [k₂.isLt]⟩, ?_, ?_, by simpa [hgi, hgk] using hnotadj⟩
    · change i.val < W₁.length + k₂.val; change i.val - W₁.length < k₂.val at hik₂; omega
    · change W₁.length + k₂.val < j.val; change k₂.val < j.val - W₁.length at hkj₂; omega

private lemma shuffleEquiv_front_back_of_lt {R : List (Syllable G)} {q p : Fin R.length}
    (hqp : q < p) (hq : ∀ t : Fin R.length, t < q → Γ.Adj (R[q]).1 (R[t]).1)
    (hp : ∀ t : Fin R.length, p < t → Γ.Adj (R[p]).1 (R[t]).1) :
    ∃ Z : List (Syllable G),
      Z.length + 2 = R.length ∧ ShuffleEquiv Γ R (R[q] :: (Z ++ [R[p]])) := by
  have hsplit_p : R = R.take p.val ++ R[p.val] :: R.drop (p.val + 1) := by
    simp [List.take_append_drop]
  have hp_sh :
      ShuffleEquiv Γ (R[p.val] :: R.drop (p.val + 1)) (R.drop (p.val + 1) ++ [R[p.val]]) := by
    simpa using shuffleEquiv_cons_append_of_adj (Γ := Γ) R[p.val] (suf := [])
      (pre := R.drop (p.val + 1)) fun a ha ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        have hlt_R : p.val + 1 + k < R.length := by rw [List.length_drop] at hk; omega
        rw [List.getElem_drop]
        exact hp ⟨p.val + 1 + k, hlt_R⟩ (by change p.val < p.val + 1 + k; omega)
  let A := R.take p.val
  have hq_A : q.val < A.length := (show A.length = p.val by simp [A]) ▸ hqp
  have hsplit_q : A = A.take q.val ++ R[q.val] :: A.drop (q.val + 1) := by
    have hs : A = A.take q.val ++ A[q.val] :: A.drop (q.val + 1) := by
      simp [List.take_append_drop]
    simpa [show A[q.val] = R[q.val] from List.getElem_take] using hs
  have hq_sh : ShuffleEquiv Γ A (R[q.val] :: (A.take q.val ++ A.drop (q.val + 1))) :=
    (shuffleEquiv_cons_iff.mpr ⟨A.take q.val, A.drop (q.val + 1), hsplit_q, fun a ha ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      have hk_q : k < q.val := by
        simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt hq_A)] using hk
      rw [show (A.take q.val)[k] = R[k] by simp [A, List.getElem_take]]
      exact hq ⟨k, Nat.lt_trans hk_q q.isLt⟩ hk_q, .refl _⟩).symm
  let Z := (A.take q.val ++ A.drop (q.val + 1)) ++ R.drop (p.val + 1)
  have htot : ShuffleEquiv Γ R (R[q] :: (Z ++ [R[p]])) := by
    have h1 : ShuffleEquiv Γ R
        ((R[q.val] :: (A.take q.val ++ A.drop (q.val + 1))) ++
          (R.drop (p.val + 1) ++ [R[p.val]])) :=
      ShuffleEquiv.trans (hsplit_p ▸ .refl _) (hq_sh.append hp_sh)
    simpa [Z, List.append_assoc] using h1
  refine ⟨Z, ?_, htot⟩; have hlen := htot.length_eq; simp at hlen; omega

private lemma length_replicate_flatten {α : Type*} (m : ℕ) (R : List α) :
    (List.replicate m R).flatten.length = m * R.length := by
  induction m <;> simp [List.replicate_succ, Nat.succ_mul, Nat.add_comm, *]

private lemma getElem_replicate_flatten {α : Type*} (m : ℕ) {R : List α} (hr : 0 < R.length) (k : ℕ)
    (hk : k < (List.replicate m R).flatten.length) :
    (List.replicate m R).flatten[k] = R[k % R.length]'(Nat.mod_lt k hr) := by
  induction m generalizing k with
  | zero => simp at hk
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hk ⊢
    if hlt : k < R.length then
      rw [List.getElem_append_left hlt]; congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    else
      have hge := Nat.le_of_not_lt hlt
      have hk_sub : k - R.length < (List.replicate m R).flatten.length := by
        rw [List.length_append] at hk; omega
      rw [List.getElem_append_right hge, ih (k - R.length) hk_sub]; congr 1
      conv_rhs => rw [show k = R.length + (k - R.length) by omega, Nat.add_mod_left]

private lemma isReducedWord_replicate_flatten {R : List (Syllable G)} (hR : IsReducedWord Γ R)
    (hr : 0 < R.length)
    (hno_wrap : ¬ ∃ p q : Fin R.length, (R[p]).1 = (R[q]).1 ∧
      (∀ t : Fin R.length, p < t → Γ.Adj (R[p]).1 (R[t]).1) ∧
      (∀ t : Fin R.length, t < q → Γ.Adj (R[p]).1 (R[t]).1))
    (m : ℕ) : IsReducedWord Γ (List.replicate m R).flatten := by
  rw [isReducedWord_def] at hR ⊢
  have hget_mul (c : ℕ) (t : Fin R.length)
      (hK : R.length * c + t.val < (List.replicate m R).flatten.length) :
      (List.replicate m R).flatten[R.length * c + t.val] = R[t] := by
    have hmod : (R.length * c + t.val) % R.length = t.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    rw [getElem_replicate_flatten m hr _ hK]; congr 1
  intro I J hIJ hv
  have hij_nat : I.val < J.val := hIJ
  let p : Fin R.length := ⟨I.val % R.length, Nat.mod_lt I.val hr⟩
  let q : Fin R.length := ⟨J.val % R.length, Nat.mod_lt J.val hr⟩
  have hget_I : (List.replicate m R).flatten[I] = R[p] :=
    getElem_replicate_flatten m hr I.val I.isLt
  have hpq_v : (R[p]).1 = (R[q]).1 := by
    simpa [hget_I, getElem_replicate_flatten m hr J.val J.isLt] using hv
  have hdivI := Nat.div_add_mod I.val R.length; have hdivJ := Nat.div_add_mod J.val R.length
  have hp_lt := Nat.mod_lt I.val hr; have hq_lt := Nat.mod_lt J.val hr
  rcases Nat.eq_or_lt_of_le (Nat.div_le_div_right (c := R.length) hij_nat.le) with hab_eq | hab_lt
  · have hmul_eq := congrArg (R.length * ·) hab_eq
    obtain ⟨k₀, hpk₀, hk₀q, hnotadj⟩ :=
      hR p q (by change I.val % R.length < J.val % R.length; omega) hpq_v
    have hk₀_lt_q : k₀.val < J.val % R.length := hk₀q
    have hp_lt_k₀ : I.val % R.length < k₀.val := hpk₀
    have hK_lt_J : R.length * (I.val / R.length) + k₀.val < J.val := by omega
    have hI_lt_K : I.val < R.length * (I.val / R.length) + k₀.val := by omega
    have hK_lt := hK_lt_J.trans J.isLt
    exact ⟨⟨R.length * (I.val / R.length) + k₀.val, hK_lt⟩, hI_lt_K, hK_lt_J, by
      simpa [hget_I, hget_mul (I.val / R.length) k₀ hK_lt] using hnotadj⟩
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hab_lt) with hb_eq | hb_gt
    · have hmul_succ :
          R.length * (J.val / R.length) = R.length * (I.val / R.length) + R.length := by
        rw [← hb_eq, Nat.mul_succ]
      classical by_contra! hall; apply hno_wrap
      refine ⟨p, q, hpq_v, fun t hpt ↦ ?_, fun t htq ↦ ?_⟩
      · have hpt' : I.val % R.length < t.val := hpt; have ht_lt := t.isLt
        have hI_lt_K : I.val < R.length * (I.val / R.length) + t.val := by omega
        have hK_lt_J : R.length * (I.val / R.length) + t.val < J.val := by omega
        have hK_lt := hK_lt_J.trans J.isLt
        simpa [hget_I, hget_mul (I.val / R.length) t hK_lt] using
          hall ⟨R.length * (I.val / R.length) + t.val, hK_lt⟩ hI_lt_K hK_lt_J
      · have htq' : t.val < J.val % R.length := htq
        have hI_lt_K : I.val < R.length * (J.val / R.length) + t.val := by omega
        have hK_lt_J : R.length * (J.val / R.length) + t.val < J.val := by omega
        have hK_lt := hK_lt_J.trans J.isLt
        simpa [hget_I, hget_mul (J.val / R.length) t hK_lt] using
          hall ⟨R.length * (J.val / R.length) + t.val, hK_lt⟩ hI_lt_K hK_lt_J
    · have hmul1 :
          R.length * (I.val / R.length + 1) = R.length * (I.val / R.length) + R.length :=
        Nat.mul_succ _ _
      have hmul2 :
          R.length * (I.val / R.length) + R.length + R.length ≤ R.length * (J.val / R.length) := by
        have hle := Nat.mul_le_mul_left R.length hb_gt; rwa [Nat.mul_succ, Nat.mul_succ] at hle
      have hp_eq : p.val = I.val % R.length := rfl
      have hI_lt_K : I.val < R.length * (I.val / R.length + 1) + p.val := by omega
      have hK_lt_J : R.length * (I.val / R.length + 1) + p.val < J.val := by omega
      have hK_lt := hK_lt_J.trans J.isLt
      have hget_K := hget_mul (I.val / R.length + 1) p hK_lt
      exact ⟨⟨R.length * (I.val / R.length + 1) + p.val, hK_lt⟩, hI_lt_K, hK_lt_J, by
        simp [hget_I, hget_K]⟩

private lemma evalWord_replicate_flatten (R : List (Syllable G)) (m : ℕ) :
    evalWord Γ (List.replicate m R).flatten = evalWord Γ R ^ m := by
  induction m <;> simp [List.replicate_succ, pow_succ', *]

/-- **Clique Conjugacy of Finite-Order Elements**: every element of finite order in `GraphProduct Γ
G` is conjugate to an element of `parabolicSubgroup Γ G C` for some finite clique `C : Finset V` of
`Γ`. -/
theorem exists_isConj_mem_parabolicSubgroup_of_isOfFinOrder {g : GraphProduct Γ G}
    (hg : IsOfFinOrder g) :
    ∃ C : Finset V, Γ.IsClique (C : Set V) ∧
      ∃ h ∈ parabolicSubgroup Γ G (C : Set V), IsConj g h := by
  classical
  obtain ⟨h, hconj, hmin⟩ := (measure (syllableLength (Γ := Γ) (G := G))).wf.has_min {x | IsConj g
    x} ⟨g, .refl g⟩
  if hh1 : h = 1 then subst hh1; exact ⟨∅, by simp, 1, (parabolicSubgroup Γ G _).one_mem, hconj⟩
  else
    obtain ⟨m, hm_pos, hpow_one⟩ := isOfFinOrder_iff_pow_eq_one.mp (hconj.isOfFinOrder hg)
    obtain ⟨W, hW, hW_eval⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) h
    have hlen_h : syllableLength h = W.length := hW_eval ▸ syllableLength_evalWord_of_isReducedWord
      hW
    let isCentral (v : V) : Bool := decide (∀ s ∈ W, s.1 ≠ v → Γ.Adj v s.1)
    let WC := W.filter fun s ↦ isCentral s.1; let Wrem := W.filter fun s ↦ !isCentral s.1
    have hsh_split : ShuffleEquiv Γ W (WC ++ Wrem) := shuffleEquiv_filter_partition W
      (fun s ↦ isCentral s.1) fun _ _ t ht hps hpt ↦ (of_decide_eq_true hps) t ht fun heq ↦ by
        rw [heq, hps] at hpt; exact Bool.noConfusion hpt
    have hred_split := (hsh_split.isReducedWord_iff).mp hW
    have hWC_clique : ∀ s ∈ WC, ∀ t ∈ WC, s.1 ≠ t.1 → Γ.Adj s.1 t.1 := fun s hs t ht hne ↦ by
      rw [List.mem_filter] at hs ht; exact (of_decide_eq_true hs.2) t ht.1 hne.symm
    have hWC_Wrem_adj : ∀ s ∈ WC, ∀ t ∈ Wrem, Γ.Adj s.1 t.1 := fun s hs t ht ↦ by
      rw [List.mem_filter] at hs ht
      exact (of_decide_eq_true hs.2) t ht.1 fun heq ↦ by
        rw [heq, hs.2] at ht; exact Bool.noConfusion ht.2
    if hWrem_nil : Wrem = [] then
      refine ⟨wordSupport WC, fun u hu v hv huv ↦ ?_, h, ?_, hconj⟩
      · rw [Finset.mem_coe, mem_wordSupport_iff] at hu hv
        rcases hu with ⟨s, hs, rfl⟩; rcases hv with ⟨t, ht, rfl⟩; exact hWC_clique s hs t ht huv
      · rw [mem_parabolicSubgroup_iff_support_subset, ← hW_eval,
          support_evalWord_of_isReducedWord hW,
          (show ShuffleEquiv Γ W WC by simpa [hWrem_nil] using hsh_split).wordSupport_eq]
    else
      exfalso; have hr_pos := List.length_pos_iff.mpr hWrem_nil
      have hno_wrap : ¬ ∃ p q : Fin Wrem.length, (Wrem[p]).1 = (Wrem[q]).1 ∧ (∀ t : Fin Wrem.length,
        p < t → Γ.Adj (Wrem[p]).1 (Wrem[t]).1) ∧ (∀ t : Fin Wrem.length, t < q → Γ.Adj (Wrem[p]).1
        (Wrem[t]).1) := by
        rintro ⟨p, q, hpq_v, hp_after, hq_before⟩
        rcases lt_trichotomy p q with hp_lt_q | rfl | hq_lt_p
        · have hadj_self := hp_after q hp_lt_q; rw [← hpq_v] at hadj_self
          exact Γ.loopless.irrefl _ hadj_self
        · have hp_mem : Wrem[p] ∈ Wrem := List.getElem_mem p.isLt
          have hp_not_cent : isCentral (Wrem[p]).1 = false := by
            simpa using (List.mem_filter.mp hp_mem).2
          have hcent_true : isCentral (Wrem[p]).1 = true := decide_eq_true fun s hs hs_ne ↦ by
            rcases List.mem_append.mp (hsh_split.perm.mem_iff.mp hs) with hs_C | hs_rem
            · exact (hWC_Wrem_adj s hs_C Wrem[p] hp_mem).symm
            · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hs_rem
              have htp_ne : t ≠ p.val := fun htp ↦ by subst htp; exact hs_ne rfl
              exact (lt_or_gt_of_ne htp_ne).elim (hq_before ⟨t, ht⟩) (hp_after ⟨t, ht⟩)
          rw [hcent_true] at hp_not_cent; exact Bool.noConfusion hp_not_cent
        · obtain ⟨Z, hZ_len, hZ_sh⟩ := shuffleEquiv_front_back_of_lt hq_lt_p
            (fun t ht ↦ hpq_v ▸ hq_before t ht) hp_after
          rcases hWq : Wrem[q] with ⟨v, xq, hxq⟩; rcases hWp : Wrem[p] with ⟨vp, xp, hxp⟩
          have hvp : vp = v := by simpa [hWp, hWq] using hpq_v
          subst vp; rw [hWq, hWp] at hZ_sh
          let c : GraphProduct Γ G := (of Γ G v xq)⁻¹; let h' := c * h * c⁻¹
          have hc_comm_WC : Commute c (evalWord Γ WC) := Commute.inv_left <| by
            simpa using commute_evalWord_of_adj_all (Γ := Γ) (W₁ := [⟨v, ⟨xq, hxq⟩⟩]) (W₂ := WC) fun
              a ha s hs ↦ by
                rw [List.mem_singleton.mp ha, ← hWq]
                exact (hWC_Wrem_adj s hs Wrem[q] (List.getElem_mem q.isLt)).symm
          have hh'_eq : h' = evalWord Γ WC * evalWord Γ Z * of Γ G v (xp * xq) := by
            have heval_h : h = evalWord Γ WC * (of Γ G v xq * evalWord Γ Z * of Γ G v xp) := by
              rw [← hW_eval, hsh_split.evalWord_eq, evalWord_append, hZ_sh.evalWord_eq]
              simp [mul_assoc]
            dsimp only [h']; rw [heval_h, ← mul_assoc c, hc_comm_WC.eq]
            simp [c, mul_assoc, ← map_mul]
          refine hmin h' (hconj.trans (isConj_iff.mpr ⟨c, rfl⟩)) (show syllableLength h' <
            syllableLength h from ?_)
          have : WC.length + Wrem.length = W.length := by
            have hl := hsh_split.length_eq; simp at hl; omega
          if hprod : xp * xq = 1 then
            have hh'_w : h' = evalWord Γ (WC ++ Z) := by
              rw [hh'_eq, hprod, map_one, mul_one, evalWord_append]
            have hle := hh'_w ▸ syllableLength_evalWord_le (Γ := Γ) (WC ++ Z)
            rw [List.length_append] at hle; rw [hlen_h]; omega
          else
            let sp : Syllable G := ⟨v, ⟨xp * xq, hprod⟩⟩
            have hh'_w : h' = evalWord Γ (WC ++ Z ++ [sp]) := by
              rw [hh'_eq, evalWord_append, evalWord_append, evalWord_singleton]
            have hle := hh'_w ▸ syllableLength_evalWord_le (Γ := Γ) (WC ++ Z ++ [sp])
            simp only [List.length_append, List.length_singleton] at hle; rw [hlen_h]; omega
      have hpow_rem_red := isReducedWord_replicate_flatten (hred_split.of_isSuffix ⟨WC, rfl⟩) hr_pos
        hno_wrap m
      have hWC_nodup := nodup_fst_of_isReducedWord_clique (hred_split.of_isPrefix ⟨Wrem, rfl⟩)
        hWC_clique
      obtain ⟨WC', hWC'_nodup, hWC'_sub, hWC'_eval⟩ := exists_pow_word_of_nodup_clique WC m
        hWC_nodup hWC_clique
      have hcomb_red : IsReducedWord Γ (WC' ++ (List.replicate m Wrem).flatten) :=
        isReducedWord_append_of_nodup_disjoint hWC'_nodup hpow_rem_red fun s hs t ht heq ↦ by
          obtain ⟨s₀, hs₀, hs₀_v⟩ := List.mem_map.mp (hWC'_sub s hs); rw [List.mem_filter] at hs₀
          obtain ⟨L, hL, htL⟩ := List.mem_flatten.mp ht
          rcases List.mem_replicate.mp hL with ⟨_, rfl⟩; rw [List.mem_filter] at htL
          rw [← heq, ← hs₀_v, hs₀.2] at htL; exact Bool.noConfusion htL.2
      have hcomb_nil := (evalWord_eq_one_iff hcomb_red).mp <| by
        rw [evalWord_append, hWC'_eval, evalWord_replicate_flatten, ← (commute_evalWord_of_adj_all
          hWC_Wrem_adj).mul_pow, ← evalWord_append, ← hsh_split.evalWord_eq, hW_eval, hpow_one]
      have hnil := congrArg List.length hcomb_nil
      simp only [List.length_append, List.length_nil, length_replicate_flatten] at hnil
      exact (Nat.ne_of_gt (Nat.mul_pos hm_pos hr_pos)) (by omega)

/-- Lifting form of clique conjugacy: every finite-order element of `GraphProduct Γ G` is conjugate
to `induceHom Γ G C x` for some finite clique `C : Finset V`. -/
theorem exists_isConj_induceHom_of_isOfFinOrder {g : GraphProduct Γ G} (hg : IsOfFinOrder g) :
    ∃ C : Finset V, Γ.IsClique (C : Set V) ∧
      ∃ x : GraphProduct (Γ.induce (C : Set V)) (fun u ↦ G u),
        IsConj g (induceHom Γ G (C : Set V) x) := by
  obtain ⟨C, hC, _, hx, hconj⟩ := exists_isConj_mem_parabolicSubgroup_of_isOfFinOrder hg
  obtain ⟨x, rfl⟩ := mem_parabolicSubgroup_def.mp hx
  exact ⟨C, hC, x, hconj⟩

/-- **Torsion-Freeness Criterion**: `GraphProduct Γ G` is torsion-free iff every `G v` is. -/
@[simp] theorem isMulTorsionFree_iff :
    IsMulTorsionFree (GraphProduct Γ G) ↔ ∀ v, IsMulTorsionFree (G v) := by
  refine ⟨fun _ v ↦ .of_not_isOfFinOrder fun x hx hfin ↦ not_isOfFinOrder_of_isMulTorsionFree (by
    simpa using hx) ((of Γ G v).isOfFinOrder hfin), fun hTF ↦ .of_not_isOfFinOrder fun g hg_ne hfin
    ↦ ?_⟩
  obtain ⟨C, hC, x, hconj⟩ := exists_isConj_induceHom_of_isOfFinOrder hfin
  have hx_ne : x ≠ 1 := fun hx1 ↦ hg_ne (isConj_one_right.mp ((by simp [hx1] : induceHom Γ G C x =
    1) ▸ hconj).symm)
  have hx_fin := ((induceHom_injective Γ G (C : Set V)).isOfFinOrder_iff).mp (hconj.isOfFinOrder
    hfin)
  let e := induceEquivPiOfIsClique G hC
  have : ∀ u : (C : Set V), IsMulTorsionFree (G u) := fun u ↦ hTF u.val
  exact not_isOfFinOrder_of_isMulTorsionFree (fun he1 ↦ hx_ne (e.injective (he1.trans (map_one
    e).symm))) (e.toMonoidHom.isOfFinOrder hx_fin)

/-- A graph product of torsion-free groups over any simple graph is torsion-free. -/
instance instIsMulTorsionFree [∀ v, IsMulTorsionFree (G v)] : IsMulTorsionFree (GraphProduct Γ G) :=
  isMulTorsionFree_iff.mpr ‹_›

end Torsion

section Witnesses

private def fin2Syllable (i : Fin 2) : Syllable (V := Fin 2) (fun _ ↦ Multiplicative ℤ) :=
  ⟨i, ⟨Multiplicative.ofAdd (1 : ℤ), fun h ↦ Int.one_ne_zero (Multiplicative.ofAdd.injective h)⟩⟩

/-- Positive witness on `SimpleGraph (Fin 2)`: `[0, 1, 0]` is reduced and nontrivial over `⊥`. -/
theorem exists_nontrivial_isReducedWord_fin2 :
    ∃ W : List (Syllable (V := Fin 2) (fun _ ↦ Multiplicative ℤ)),
      W.length = 3 ∧ IsReducedWord (⊥ : SimpleGraph (Fin 2)) W ∧
        evalWord (⊥ : SimpleGraph (Fin 2)) W ≠ 1 := by
  have hred : IsReducedWord (⊥ : SimpleGraph (Fin 2)) [fin2Syllable 0, fin2Syllable 1, fin2Syllable
    0] := isReducedWord_bot_iff.mpr (.cons_cons (by decide) (.cons_cons (by decide) (.singleton _)))
  refine ⟨[fin2Syllable 0, fin2Syllable 1, fin2Syllable 0], rfl, hred, fun h1 ↦ ?_⟩
  have hnil := (evalWord_eq_one_iff hred).mp h1; simp at hnil

/-- Negative witness on `SimpleGraph (Fin 2)`: `[0, 1, 0]` is not reduced over `⊤`. -/
theorem exists_nontrivial_not_isReducedWord_fin2 :
    ∃ W : List (Syllable (V := Fin 2) (fun _ ↦ Multiplicative ℤ)),
      W.IsChain (fun s t ↦ s.1 ≠ t.1) ∧ ¬ IsReducedWord (⊤ : SimpleGraph (Fin 2)) W := by
  refine ⟨[fin2Syllable 0, fin2Syllable 1, fin2Syllable 0], .cons_cons (by decide) (.cons_cons (by
    decide) (.singleton _)), fun hred ↦ ?_⟩
  obtain ⟨k, hk0, hk2, hnotadj⟩ := (isReducedWord_def (⊤ : SimpleGraph (Fin 2)) _).mp hred
    ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) rfl
  have hk1 : k = ⟨1, by decide⟩ :=
    Fin.ext (by change 0 < k.val at hk0; change k.val < 2 at hk2; change k.val = 1; omega)
  exact hnotadj (hk1 ▸ by decide)

/-- Positive and negative witnesses for `IsMulTorsionFree` on `⊤ : SimpleGraph (Fin 2)`. -/
theorem isMulTorsionFree_witness_fin2 :
    IsMulTorsionFree (GraphProduct (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Multiplicative ℤ)) ∧
      ¬ IsMulTorsionFree (GraphProduct (⊤ : SimpleGraph (Fin 2))
        (fun _ ↦ Multiplicative (ZMod 2))) := by
  refine ⟨inferInstance, fun hall ↦ ?_⟩
  have := (isMulTorsionFree_iff.mp hall) 0
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (sq_eq_one.mp (by decide))

end Witnesses

end GraphProduct

end SimpleGraph
