module

public import PaperLib.Dynamics.HybridSystem.Preisach.Relay
public import PaperLib.Dynamics.HybridSystem.Preisach.StackTrajectory
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Staircase Active Region and Mayergoyz's Wiping-Out Theorem

Geometric staircase region $A(\Pi) \subseteq \mathcal{T}$ determined by an alternating extremum
stack and Mayergoyz's wiping-out theorem showing that the continuous Preisach operator factors
completely through the extremum stack:

1. **Staircase active region (`Dynamics.inStaircase`, `Dynamics.staircaseRegion`)**:
   union of horizontal strips $\{(\alpha, \beta) \in \mathcal{T} : m_{i-1} < \beta \le m_i,\;
   \alpha < M_i\}$ (with $m_0 = -\infty$), its Borel measurability
   `Dynamics.measurableSet_staircaseRegion`, and the stack-indexed Preisach functional
   `Dynamics.preisachStackEval`.
2. **Mayergoyz's wiping-out theorem**:
   - Pointwise relay coincidence `Dynamics.preisachRelay_eq_true_iff_mem_staircaseRegion`: for every
     nonempty input word $w \in \mathbb{R}^+$ and $(\alpha, \beta) \in \mathcal{T}$,
     $\hat{\gamma}_{\alpha,\beta}[w] = 1 \iff (\alpha, \beta) \in A(\Pi(w))$.
   - Active set equality `Dynamics.activeRelaySet_eq_staircaseRegion` and trajectory version
     `Dynamics.activeRelaySet_trajectory_eq_staircaseRegion`.
   - Operator factorization `Dynamics.preisachOperator_eq_preisachStackEval`,
     `Dynamics.preisachOperator_grid_eq_preisachStackEval`, and
     `Dynamics.preisachOperator_trajectory_eq_preisachStackEval`:
     $\mathcal{P}(\mu, u_{0:t}) = F_\mu(\Pi_t)$.

## Main declarations

- `Dynamics.inStaircase`, `Dynamics.inStaircase_def`, `Dynamics.inStaircase_nil`,
  `Dynamics.inStaircase_cons`, `Dynamics.inStaircase_append`, `Dynamics.staircaseRegion`,
  `Dynamics.staircaseRegion_def`, `Dynamics.mem_staircaseRegion_iff`,
  `Dynamics.staircaseRegion_subset_preisachTriangle`, `Dynamics.measurableSet_staircaseRegion`:
  staircase active region in $\mathcal{T}$.
- `Dynamics.preisachStackEval`, `Dynamics.preisachStackEval_def`: stack-indexed Preisach
  functional $F_\mu(\Pi) = \int_{A(\Pi)} \mu\,d\alpha\,d\beta$.
- `Dynamics.preisachRelay_eq_true_iff_inStaircase`,
  `Dynamics.preisachRelay_eq_true_iff_mem_staircaseRegion`,
  `Dynamics.preisachRelay_trajectory_eq_true_iff_mem_staircaseRegion`,
  `Dynamics.activeRelaySet_eq_staircaseRegion`,
  `Dynamics.activeRelaySet_trajectory_eq_staircaseRegion`,
  `Dynamics.preisachOperator_eq_preisachStackEval`,
  `Dynamics.preisachOperator_grid_eq_preisachStackEval`,
  `Dynamics.preisachOperator_trajectory_eq_preisachStackEval`: Mayergoyz's wiping-out theorem.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace Dynamics

section StaircaseWipingOut

/-- Recursive predicate expressing membership of `p = (α, β)` in the union of staircase strips
with lower sentinel `lo` (`none` for $-\infty$, `some m` for $m_{i-1}$). -/
def inStaircase (lo : Option ℝ) : List (ℝ × ℝ) → ℝ × ℝ → Prop
  | [], _ => False
  | (M, m) :: rest, p =>
      (Option.elim lo True (· < p.2) ∧ p.2 ≤ m ∧ p.1 < M) ∨ inStaircase (some m) rest p

/-- Definitional expansion of `Dynamics.inStaircase`. -/
theorem inStaircase_def (lo : Option ℝ) (pairs : List (ℝ × ℝ)) (p : ℝ × ℝ) :
    inStaircase lo pairs p =
      match pairs with
      | [] => False
      | (M, m) :: rest =>
          (Option.elim lo True (· < p.2) ∧ p.2 ≤ m ∧ p.1 < M) ∨
            inStaircase (some m) rest p := by
  cases pairs <;> rfl

/-- Empty pair list has empty staircase membership. -/
@[simp, grind =]
theorem inStaircase_nil (lo : Option ℝ) (p : ℝ × ℝ) :
    inStaircase lo [] p ↔ False :=
  Iff.rfl

/-- Cons unfolding of `Dynamics.inStaircase`. -/
@[simp, grind =]
theorem inStaircase_cons (lo : Option ℝ) (M m : ℝ) (rest : List (ℝ × ℝ)) (p : ℝ × ℝ) :
    inStaircase lo ((M, m) :: rest) p ↔
      (Option.elim lo True (· < p.2) ∧ p.2 ≤ m ∧ p.1 < M) ∨ inStaircase (some m) rest p :=
  Iff.rfl

/-- Append decomposition of `Dynamics.inStaircase`. -/
theorem inStaircase_append (lo : Option ℝ) (l₁ l₂ : List (ℝ × ℝ)) (p : ℝ × ℝ) :
    inStaircase lo (l₁ ++ l₂) p ↔
      inStaircase lo l₁ p ∨
        inStaircase (match l₁.getLast? with | none => lo | some q => some q.2) l₂ p := by
  induction l₁ generalizing lo with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    rcases rest with - | ⟨q', rest'⟩
    · simp
    · have ih' := ih (some m)
      simp only [List.cons_append] at ih' ⊢
      conv_lhs => rw [inStaircase_cons, ih']
      conv_rhs => rw [inStaircase_cons]
      simp only [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil q' rest'),
        or_assoc]

/-- Staircase active region $A(\Pi) \subseteq \mathcal{T}$ determined by an alternating
extremum stack `s : ExtremumStack ℝ`. -/
def staircaseRegion (s : ExtremumStack ℝ) : Set (ℝ × ℝ) :=
  {p ∈ preisachTriangle | inStaircase none s.pairs p}

/-- Definitional expansion of `Dynamics.staircaseRegion`. -/
theorem staircaseRegion_def (s : ExtremumStack ℝ) :
    staircaseRegion s = {p ∈ preisachTriangle | inStaircase none s.pairs p} :=
  rfl

/-- Membership characterization for `Dynamics.staircaseRegion`. -/
@[simp, grind =]
theorem mem_staircaseRegion_iff (s : ExtremumStack ℝ) (p : ℝ × ℝ) :
    p ∈ staircaseRegion s ↔ p ∈ preisachTriangle ∧ inStaircase none s.pairs p :=
  Iff.rfl

/-- Every staircase active region is contained in `preisachTriangle`. -/
theorem staircaseRegion_subset_preisachTriangle (s : ExtremumStack ℝ) :
    staircaseRegion s ⊆ preisachTriangle :=
  fun _ hp ↦ hp.1

private lemma measurableSet_inStaircase (lo : Option ℝ) (pairs : List (ℝ × ℝ)) :
    MeasurableSet {p : ℝ × ℝ | inStaircase lo pairs p} := by
  induction pairs generalizing lo with
  | nil => simp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    have heq :
        {p : ℝ × ℝ | inStaircase lo ((M, m) :: rest) p} =
          ({p : ℝ × ℝ | Option.elim lo True (· < p.2)} ∩
            {p : ℝ × ℝ | p.2 ≤ m} ∩ {p : ℝ × ℝ | p.1 < M}) ∪
            {p : ℝ × ℝ | inStaircase (some m) rest p} := by
      ext p
      simp [and_assoc]
    rw [heq]
    have hlo : MeasurableSet {p : ℝ × ℝ | Option.elim lo True (· < p.2)} := by
      cases lo with
      | none => simp
      | some m₀ => exact measurableSet_Ioi.preimage measurable_snd
    exact ((hlo.inter (measurableSet_Iic.preimage measurable_snd)).inter
      (measurableSet_Iio.preimage measurable_fst)).union (ih (some m))

/-- Every staircase active region `staircaseRegion s` is Borel measurable. -/
theorem measurableSet_staircaseRegion (s : ExtremumStack ℝ) :
    MeasurableSet (staircaseRegion s) :=
  measurableSet_preisachTriangle.inter (measurableSet_inStaircase none s.pairs)

/-- Stack-indexed Preisach functional
$F_\mu(\Pi) = \iint_{A(\Pi)} \mu(\alpha, \beta)\,d\alpha\,d\beta$. -/
noncomputable def preisachStackEval
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (s : ExtremumStack ℝ) : ℝ :=
  ∫ p in staircaseRegion s, μ p

/-- Definitional expansion of `Dynamics.preisachStackEval`. -/
theorem preisachStackEval_def
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (s : ExtremumStack ℝ) :
    preisachStackEval μ s = ∫ p in staircaseRegion s, μ p :=
  rfl

private lemma relayStepBool_eq_true_iff (α β x : ℝ) (q : Bool) :
    relayStepBool α β x q = true ↔ α < x ∨ (β ≤ x ∧ q = true) := by
  rw [relayStepBool_def]
  by_cases hxa : x > α
  · simp [hxa]
  · by_cases hxb : x < β
    · have hbx : ¬ β ≤ x := not_le.mpr hxb
      simp [hxa, hxb, hbx]
    · have hbx : β ≤ x := not_lt.mp hxb
      simp [hxa, hxb, hbx]

private lemma inStaircase_of_chain_sublevel (lo : Option ℝ) (l : List (ℝ × ℝ))
    (hne : l ≠ []) (hfst : l.IsChain (fun p q ↦ q.1 < p.1))
    (hsnd : l.IsChain (fun p q ↦ p.2 < q.2)) (hle : ∀ q ∈ l, q.2 ≤ q.1)
    {c : ℝ} (hc : c ≤ (l.getLast hne).2)
    {p : ℝ × ℝ} (hlo : Option.elim lo True (· < p.2))
    (hpβ : p.2 ≤ p.1) (hpα : p.1 < c) :
    inStaircase lo l p := by
  induction l generalizing lo with
  | nil => exact absurd rfl hne
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    rcases rest with - | ⟨q', rest'⟩
    · simp only [List.getLast_singleton] at hc
      exact Or.inl ⟨hlo, hpβ.trans (hpα.le.trans hc),
        hpα.trans_le (hc.trans (hle (M, m) List.mem_cons_self))⟩
    · have hne' : q' :: rest' ≠ [] := List.cons_ne_nil q' rest'
      have hc' : c ≤ ((q' :: rest').getLast hne').2 := by
        simpa [List.getLast_cons hne'] using hc
      have hM_ge : c ≤ M := by
        have hmem_last : (q' :: rest').getLast hne' ∈ q' :: rest' := List.getLast_mem hne'
        have hlt_M : ((q' :: rest').getLast hne').1 < M := hfst.rel_cons hmem_last
        have hle_last : ((q' :: rest').getLast hne').2 ≤ ((q' :: rest').getLast hne').1 :=
          hle _ (List.mem_cons_of_mem (M, m) hmem_last)
        exact hc'.trans (hle_last.trans hlt_M.le)
      rcases le_or_gt p.2 m with hpm | hm_lt
      · exact Or.inl ⟨hlo, hpm, hpα.trans_le hM_ge⟩
      · exact Or.inr (ih (some m) hne' hfst.tail hsnd.tail
          (fun r hr ↦ hle r (List.mem_cons_of_mem (M, m) hr)) hc' hm_lt)

private lemma inStaircase_of_le_getLast_of_forall_lt (lo : Option ℝ) (l : List (ℝ × ℝ))
    (hne : l ≠ []) (hsnd : l.IsChain (fun p q ↦ p.2 < q.2))
    {p : ℝ × ℝ} (hlo : Option.elim lo True (· < p.2))
    (hpβ : p.2 ≤ (l.getLast hne).2) (hpα : ∀ q ∈ l, p.1 < q.1) :
    inStaircase lo l p := by
  induction l generalizing lo with
  | nil => exact absurd rfl hne
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    have hM : p.1 < M := hpα (M, m) List.mem_cons_self
    rcases rest with - | ⟨q', rest'⟩
    · exact Or.inl ⟨hlo, by simpa using hpβ, hM⟩
    · have hne' : q' :: rest' ≠ [] := List.cons_ne_nil q' rest'
      rcases le_or_gt p.2 m with hpm | hm_lt
      · exact Or.inl ⟨hlo, hpm, hM⟩
      · refine Or.inr (ih (some m) hne' hsnd.tail hm_lt ?_ ?_)
        · simpa [List.getLast_cons hne'] using hpβ
        · exact fun r hr ↦ hpα r (List.mem_cons_of_mem (M, m) hr)

private lemma snd_le_of_inStaircase {lo : Option ℝ} {l : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : inStaircase lo l p) :
    ∃ q ∈ l, p.2 ≤ q.2 := by
  induction l generalizing lo with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    rcases hp with ⟨_, hpm, _⟩ | hrest
    · exact ⟨(M, m), List.mem_cons_self, hpm⟩
    · obtain ⟨r, hr, hpr⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem (M, m) hr, hpr⟩

private lemma fst_lt_of_inStaircase {lo : Option ℝ} {l : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : inStaircase lo l p) :
    ∃ q ∈ l, p.1 < q.1 := by
  induction l generalizing lo with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    rcases hp with ⟨_, _, hpM⟩ | hrest
    · exact ⟨(M, m), List.mem_cons_self, hpM⟩
    · obtain ⟨r, hr, hpr⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem (M, m) hr, hpr⟩

private lemma lt_of_inStaircase_some (m₀ : ℝ) {l : List (ℝ × ℝ)}
    (hsnd : l.IsChain (fun p q ↦ p.2 < q.2))
    (hhead : ∀ q ∈ l.head?, m₀ < q.2)
    {p : ℝ × ℝ} (hp : inStaircase (some m₀) l p) :
    m₀ < p.2 := by
  induction l generalizing m₀ with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨M, m⟩
    rcases hp with ⟨hm₀, _, _⟩ | hrest
    · exact hm₀
    · exact (hhead (M, m) rfl).trans
        (ih m hsnd.tail (fun r hr ↦ hsnd.rel_head? hr) hrest)

private lemma mem_takeWhile {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hpa
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx
    · simp at hx

private lemma inStaircase_step_iff (s : ExtremumStack ℝ) (x : ℝ) {p : ℝ × ℝ}
    (hp : p.2 ≤ p.1) :
    inStaircase none (s.step x).pairs p ↔
      p.1 < x ∨ (p.2 ≤ x ∧ inStaircase none s.pairs p) := by
  rcases lt_trichotomy x s.currentLevel with hlt | rfl | hgt
  · obtain ⟨hrest, hpairs, _⟩ := ExtremumStack.stepWithOps_of_lt hlt
    let pref := s.pairs.takeWhile (fun q ↦ decide (q.2 < x))
    let rest := s.pairs.dropWhile (fun q ↦ decide (q.2 < x))
    have hsplit : s.pairs = pref ++ rest :=
      (List.takeWhile_append_dropWhile).symm
    have hcons : rest = rest.head hrest :: rest.tail := (List.cons_head_tail hrest).symm
    have hnot : decide ((rest.head hrest).2 < x) = false :=
      ExtremumStack.head_dropWhile_not _ s.pairs hrest
    have hxle_head : x ≤ (rest.head hrest).2 := not_lt.mp (fun h ↦ by simp [h] at hnot)
    have htail_contrad :
        ∀ (hpx : p.2 ≤ x), ¬ inStaircase (some (rest.head hrest).2) rest.tail p := by
      intro hpx htail
      have hsnd_rest : rest.IsChain (fun a b ↦ a.2 < b.2) :=
        s.chain_snd.suffix (List.dropWhile_suffix _)
      rw [hcons] at hsnd_rest
      have hlt_m := lt_of_inStaircase_some (rest.head hrest).2 hsnd_rest.tail
        (fun r hr ↦ hsnd_rest.rel_head? hr) htail
      exact absurd (hpx.trans hxle_head) (not_le.mpr hlt_m)
    constructor
    · intro h
      rw [hpairs, inStaircase_append] at h
      rcases h with hpref | htop
      · obtain ⟨q, hq_mem, hpq⟩ := snd_le_of_inStaircase hpref
        have hdec : decide (q.2 < x) = true :=
          @mem_takeWhile (ℝ × ℝ) (fun r ↦ decide (r.2 < x)) s.pairs q hq_mem
        have hqx : q.2 < x := decide_eq_true_iff.mp hdec
        refine Or.inr ⟨(hpq.trans_lt hqx).le, ?_⟩
        rw [hsplit, inStaircase_append]
        exact Or.inl hpref
      · simp only [inStaircase_cons, inStaircase_nil, or_false] at htop
        rcases htop with ⟨hlo, hpx, hpM⟩
        refine Or.inr ⟨hpx, ?_⟩
        rw [hsplit, hcons, inStaircase_append, inStaircase_cons]
        exact Or.inr (Or.inl ⟨hlo, hpx.trans hxle_head, hpM⟩)
    · rintro (hpα | ⟨hpx, hs_mem⟩)
      · have hsub : inStaircase none s.pairs p :=
          inStaircase_of_chain_sublevel none s.pairs s.nonempty s.chain_fst s.chain_snd
            s.last_le hlt.le trivial hp hpα
        have hpx : p.2 ≤ x := hp.trans hpα.le
        rw [hpairs, inStaircase_append]
        rw [hsplit, hcons, inStaircase_append, inStaircase_cons] at hsub
        rcases hsub with hpref | ⟨hlo, _, hpM⟩ | htail
        · exact Or.inl hpref
        · refine Or.inr (Or.inl ⟨?_, hpx, ?_⟩)
          · exact hlo
          · exact hpM
        · exact absurd htail (htail_contrad hpx)
      · rw [hpairs, inStaircase_append]
        rw [hsplit, hcons, inStaircase_append, inStaircase_cons] at hs_mem
        rcases hs_mem with hpref | ⟨hlo, _, hpM⟩ | htail
        · exact Or.inl hpref
        · refine Or.inr (Or.inl ⟨?_, hpx, ?_⟩)
          · exact hlo
          · exact hpM
        · exact absurd htail (htail_contrad hpx)
  · rw [ExtremumStack.step_of_eq rfl]
    constructor
    · intro h
      obtain ⟨q, hq, hpq⟩ := snd_le_of_inStaircase h
      exact Or.inr ⟨hpq.trans (s.snd_le_currentLevel hq), h⟩
    · rintro (hpα | ⟨_, h⟩)
      · exact inStaircase_of_chain_sublevel none s.pairs s.nonempty s.chain_fst s.chain_snd
          s.last_le le_rfl trivial hp hpα
      · exact h
  · obtain ⟨hpairs, _⟩ := ExtremumStack.stepWithOps_of_gt hgt
    let kept := s.pairs.takeWhile (fun q ↦ decide (x < q.1))
    let dropped := s.pairs.dropWhile (fun q ↦ decide (x < q.1))
    have hsplit : s.pairs = kept ++ dropped :=
      (List.takeWhile_append_dropWhile).symm
    have hdropped_le : ∀ q ∈ dropped, q.1 ≤ x := by
      intro q hq
      rcases hd : dropped with - | ⟨d₀, ds⟩
      · rw [hd] at hq
        simp at hq
      · have hne_d : dropped ≠ [] := by rw [hd]; exact List.cons_ne_nil d₀ ds
        have hnot := ExtremumStack.head_dropWhile_not (fun q ↦ decide (x < q.1)) s.pairs hne_d
        have hd₀_eq : dropped.head hne_d = d₀ := by simp [hd]
        rw [hd₀_eq] at hnot
        have hd₀_le : d₀.1 ≤ x := not_lt.mp (fun h ↦ by simp [h] at hnot)
        have hfst_drop : (d₀ :: ds).IsChain (fun a b ↦ b.1 < a.1) := by
          rw [← hd]
          exact s.chain_fst.suffix (List.dropWhile_suffix _)
        rw [hd, List.mem_cons] at hq
        rcases hq with rfl | hq_ds
        · exact hd₀_le
        · exact (hfst_drop.rel_cons hq_ds).le.trans hd₀_le
    have hof_lt : p.1 < x → inStaircase none (kept ++ [(x, x)]) p := by
      intro hpα
      rw [inStaircase_append]
      by_cases hne_kept : kept = []
      · simp [hne_kept, hp.trans hpα.le, hpα]
      · rcases le_or_gt p.2 (kept.getLast hne_kept).2 with hp_le | hlast_lt_p
        · refine Or.inl (inStaircase_of_le_getLast_of_forall_lt none kept hne_kept
            (s.chain_snd.prefix (List.takeWhile_prefix _)) trivial hp_le fun q hq ↦ ?_)
          have hdec : decide (x < q.1) = true :=
            @mem_takeWhile (ℝ × ℝ) (fun r ↦ decide (x < r.1)) s.pairs q hq
          exact hpα.trans (decide_eq_true_iff.mp hdec)
        · refine Or.inr ?_
          rw [List.getLast?_eq_some_getLast hne_kept]
          simp [hlast_lt_p, hp.trans hpα.le, hpα]
    constructor
    · intro h
      rw [hpairs, inStaircase_append] at h
      rcases h with hkept | htop
      · have hs_mem : inStaircase none s.pairs p := by
          rw [hsplit, inStaircase_append]
          exact Or.inl hkept
        obtain ⟨q, hq, hpq⟩ := snd_le_of_inStaircase hs_mem
        exact Or.inr ⟨hpq.trans ((s.snd_le_currentLevel hq).trans hgt.le), hs_mem⟩
      · simp only [inStaircase_cons, inStaircase_nil, or_false] at htop
        exact Or.inl htop.2.2
    · rintro (hpα | ⟨_, hs_mem⟩)
      · rw [hpairs]
        exact hof_lt hpα
      · rw [hsplit, inStaircase_append] at hs_mem
        rcases hs_mem with hkept | hdrop
        · rw [hpairs, inStaircase_append]
          exact Or.inl hkept
        · obtain ⟨q, hq_drop, hpq⟩ := fst_lt_of_inStaircase hdrop
          rw [hpairs]
          exact hof_lt (hpq.trans_le (hdropped_le q hq_drop))

/-- Pointwise relay coincidence on `{p : ℝ × ℝ | p.2 ≤ p.1}` for every `w : NonemptyWord ℝ`. -/
theorem preisachRelay_eq_true_iff_inStaircase (w : NonemptyWord ℝ) {p : ℝ × ℝ}
    (hp : p.2 ≤ p.1) :
    preisachRelay p.1 p.2 w.toList = true ↔ inStaircase none (extremumStack w).pairs p := by
  induction w using NonemptyWord.snocInduction with
  | singleton x =>
    simp only [NonemptyWord.toList_singleton, preisachRelay_def, List.foldl_cons,
      List.foldl_nil, relayStepBool_eq_true_iff, Bool.false_eq_true, and_false, or_false,
      extremumStack_singleton, ExtremumStack.pairs_singleton, inStaircase_cons, inStaircase_nil,
      Option.elim_none, true_and]
    exact ⟨fun h ↦ ⟨hp.trans h.le, h⟩, fun h ↦ h.2⟩
  | snoc w x ih =>
    rw [NonemptyWord.toList_snoc, preisachRelay_concat, relayStepBool_eq_true_iff, ih,
      extremumStack_snoc, inStaircase_step_iff (extremumStack w) x hp]

/-- Mayergoyz's wiping-out theorem (pointwise relay coincidence on `preisachTriangle`): for every
nonempty input word `w : NonemptyWord ℝ` and every `(α, β) ∈ preisachTriangle`, the delayed relay
is active iff `(α, β) ∈ staircaseRegion (extremumStack w)`. -/
theorem preisachRelay_eq_true_iff_mem_staircaseRegion (w : NonemptyWord ℝ) {p : ℝ × ℝ}
    (hp : p ∈ preisachTriangle) :
    preisachRelay p.1 p.2 w.toList = true ↔ p ∈ staircaseRegion (extremumStack w) := by
  rw [mem_preisachTriangle_iff] at hp
  rw [mem_staircaseRegion_iff, preisachRelay_eq_true_iff_inStaircase w hp.2.1]
  exact ⟨fun h ↦ ⟨⟨hp.1, hp.2.1, hp.2.2⟩, h⟩, fun h ↦ h.2⟩

/-- Pointwise relay coincidence along a trajectory `u : Fin (n + 1) → ℝ` at `t : Fin (n + 1)`. -/
theorem preisachRelay_trajectory_eq_true_iff_mem_staircaseRegion {n : ℕ}
    (u : Fin (n + 1) → ℝ) (t : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ preisachTriangle) :
    preisachRelay p.1 p.2 ((NonemptyWord.ofFn u).«prefix» t.val).toList = true ↔
      p ∈ staircaseRegion (extremumStackTrajectory u t) := by
  rw [← extremumStack_prefix_ofFn]
  exact preisachRelay_eq_true_iff_mem_staircaseRegion ((NonemptyWord.ofFn u).«prefix» t.val) hp

/-- Exact set equality between the active relay set in `preisachTriangle` and `staircaseRegion`. -/
theorem activeRelaySet_eq_staircaseRegion (w : NonemptyWord ℝ) :
    {p ∈ preisachTriangle | preisachRelay p.1 p.2 w.toList = true} =
      staircaseRegion (extremumStack w) := by
  ext p
  simp only [mem_ofPred_eq, mem_staircaseRegion_iff]
  exact and_congr_right fun hp ↦
    preisachRelay_eq_true_iff_inStaircase w (mem_preisachTriangle_iff.mp hp).2.1

/-- Exact set equality along a trajectory `u : Fin (n + 1) → ℝ` at time `t : Fin (n + 1)`. -/
theorem activeRelaySet_trajectory_eq_staircaseRegion {n : ℕ}
    (u : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    {p ∈ preisachTriangle |
        preisachRelay p.1 p.2 ((NonemptyWord.ofFn u).«prefix» t.val).toList = true} =
      staircaseRegion (extremumStackTrajectory u t) := by
  rw [← extremumStack_prefix_ofFn]
  exact activeRelaySet_eq_staircaseRegion ((NonemptyWord.ofFn u).«prefix» t.val)

/-- Mayergoyz's wiping-out theorem (stack factorization of `Dynamics.preisachOperator` on
`NonemptyWord ℝ`): $\mathcal{P}_\mu(w) = F_\mu(\Pi(w))$. -/
theorem preisachOperator_eq_preisachStackEval
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (w : NonemptyWord ℝ) :
    preisachOperator μ w.toList = preisachStackEval μ (extremumStack w) := by
  rw [preisachOperator_def, preisachStackEval_def]
  have hcongr :
      ∫ p in preisachTriangle, (if preisachRelay p.1 p.2 w.toList then (1 : ℝ) else 0) * μ p =
        ∫ p in preisachTriangle, (staircaseRegion (extremumStack w)).indicator μ p := by
    refine setIntegral_congr_fun measurableSet_preisachTriangle fun p hp ↦ ?_
    by_cases hrel : preisachRelay p.1 p.2 w.toList = true
    · have hmem : p ∈ staircaseRegion (extremumStack w) :=
        (preisachRelay_eq_true_iff_mem_staircaseRegion w hp).mp hrel
      simp [hrel, hmem]
    · have hmem : p ∉ staircaseRegion (extremumStack w) :=
        fun h ↦ hrel ((preisachRelay_eq_true_iff_mem_staircaseRegion w hp).mpr h)
      simp [hrel, hmem]
  rw [hcongr, setIntegral_indicator (measurableSet_staircaseRegion (extremumStack w)),
    inter_eq_self_of_subset_right (staircaseRegion_subset_preisachTriangle (extremumStack w))]

/-- Stack factorization of `Dynamics.preisachOperator` on discrete grid words
`w : NonemptyWord (PreisachGrid L)`. -/
theorem preisachOperator_grid_eq_preisachStackEval {L : ℕ}
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (w : NonemptyWord (PreisachGrid L)) :
    preisachOperator μ w.toRealWord.toList =
      preisachStackEval μ (extremumStack w).toReal := by
  rw [preisachOperator_eq_preisachStackEval, ExtremumStack.toReal_extremumStack]

/-- Stack factorization of `Dynamics.preisachOperator` along a trajectory `u : Fin (n + 1) → ℝ`. -/
theorem preisachOperator_trajectory_eq_preisachStackEval {n : ℕ}
    (μ : MeasureTheory.Lp ℝ 2 (volume.restrict preisachTriangle))
    (u : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    preisachOperator μ ((NonemptyWord.ofFn u).«prefix» t.val).toList =
      preisachStackEval μ (extremumStackTrajectory u t) := by
  rw [← extremumStack_prefix_ofFn]
  exact preisachOperator_eq_preisachStackEval μ ((NonemptyWord.ofFn u).«prefix» t.val)

end StaircaseWipingOut

end Dynamics

end
