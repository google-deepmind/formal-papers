module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Cables
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models

/-!
# Cyclic Enumeration of Link Cycles and `ofTriangles` Link Helpers

Cyclic enumeration of finite $1$-dimensional link cycles (`IsLinkCycle`) via `Fin m` with
modular adjacency `cycAdj`, reverse characterization `isLinkCycle_of_cyclic_enum`, basepoint
rotation `IsLinkCycle.exists_cyclic_enum_at`, and `ofTriangles` link/face-count helpers for
combinatorial surface triangulations.

## Main declarations

- `PreAbstractSimplicialComplex.cycAdj`, `PreAbstractSimplicialComplex.cycNext`,
  `PreAbstractSimplicialComplex.cycPrev`.
- `PreAbstractSimplicialComplex.isLinkCycle_of_cyclic_enum`,
  `PreAbstractSimplicialComplex.IsLinkCycle.exists_cyclic_enum`,
  `PreAbstractSimplicialComplex.IsLinkCycle.exists_cyclic_enum_at`.
- `AbstractSimplicialComplex.ofTriangles_faceCount_two`,
  `AbstractSimplicialComplex.ofTriangles_vertexLink_isPure_one`,
  `AbstractSimplicialComplex.ofTriangles_vertexLink_mem_vertices`,
  `AbstractSimplicialComplex.ofTriangles_vertexLink_adj`,
  `AbstractSimplicialComplex.ofTriangles_vertexLink_isLinkCycle_of_wheel`,
  `AbstractSimplicialComplex.ofTriangles_connected_of_overlap`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.exists_two_triangles_of_edge`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.exists_nonfacialTriangle_halfStar`.
-/

public section

/-! ### 1. Cyclic enumeration of link cycles -/

namespace PreAbstractSimplicialComplex
section CyclicEnum

variable {ι : Type*}

/-- Cyclic adjacency on `Fin m`: `i` and `j` differ by `±1` modulo `m`. -/
def cycAdj (m : ℕ) (i j : Fin m) : Prop :=
  j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m

theorem cycAdj_def (m : ℕ) (i j : Fin m) :
    cycAdj m i j ↔ j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m := by rfl

@[simp, grind =]
theorem cycAdj_iff {m : ℕ} {i j : Fin m} :
    cycAdj m i j ↔ j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m := by rfl

theorem cycAdj_comm {m : ℕ} {i j : Fin m} : cycAdj m i j ↔ cycAdj m j i := by
  simp only [cycAdj_iff, or_comm]

/-- Positive and negative witnesses for `cycAdj` on `Fin 4`. -/
theorem exists_cycAdj_and_not_fin_four :
    cycAdj 4 0 1 ∧ ¬ cycAdj 4 0 2 := by
  simp [cycAdj_iff]

/-- Next index modulo `m`. -/
def cycNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

/-- Previous index modulo `m`. -/
def cycPrev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

@[simp] theorem cycNext_val {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cycNext hm i).val = (i.val + 1) % m := by rfl

@[simp] theorem cycPrev_val {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cycPrev hm i).val = (i.val + m - 1) % m := by rfl

theorem cycNext_cycPrev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycNext hm (cycPrev hm i) = i := by
  apply Fin.ext; simp only [cycNext_val, cycPrev_val]
  by_cases hi : i.val = 0
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel hm,
      Nat.mod_self]
  · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m),
      Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]

theorem cycPrev_cycNext {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycPrev hm (cycNext hm i) = i := by
  apply Fin.ext; simp only [cycNext_val, cycPrev_val]
  by_cases hi : i.val + 1 = m
  · rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
  · have hlt : i.val + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + m - 1 = i.val + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem cycAdj_iff_eq_next_or_prev {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    cycAdj m i j ↔ j = cycNext hm i ∨ j = cycPrev hm i := by
  rw [cycAdj_iff]; constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · refine Or.inr ?_
      have hi : i = cycNext hm j := Fin.ext h
      rw [hi, cycPrev_cycNext]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (congrArg Fin.val (cycNext_cycPrev hm i)).symm

private lemma cycNext_ne_cycPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cycNext (by omega : 0 < m) i ≠ cycPrev (by omega : 0 < m) i := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [cycNext_val, cycPrev_val] at hv
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
  · by_cases h1 : i.val + 1 = m
    · rw [h1, Nat.mod_self] at hv
      have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)] at hv
      have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)] at hv; omega

private lemma cycAdj_reachable_zero {m : ℕ} (hm : 3 ≤ m) :
    ∀ k (hk : k < m), Relation.ReflTransGen (cycAdj m) ⟨0, by omega⟩ ⟨k, hk⟩
  | 0, _ => .refl
  | k + 1, hk =>
    (cycAdj_reachable_zero hm k (by omega)).tail
      (Or.inl (by simp [Nat.mod_eq_of_lt hk]))

/-- A pure `1`-dimensional precomplex whose active vertices admit a cyclic enumeration of length
`m ≥ 3` is a link cycle. -/
theorem isLinkCycle_of_cyclic_enum {L : PreAbstractSimplicialComplex ι} {m : ℕ} (hm : 3 ≤ m)
    (hpure : L.IsPure 1) (c : Fin m → ι) (hc_inj : Function.Injective c)
    (hverts : L.vertices = Set.range c)
    (hadj : ∀ i j : Fin m, L.oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j) :
    L.IsLinkCycle := by
  have hm0 : 0 < m := by omega
  refine isLinkCycle_iff.mpr ⟨?_, hpure, ?_, ?_, ?_⟩
  · rw [isFinite_def, hverts]; exact Set.finite_range c
  · exact vertices_nonempty_iff.mp ⟨c ⟨0, hm0⟩, hverts ▸ Set.mem_range_self _⟩
  · intro u hu v hv
    obtain ⟨i, rfl⟩ := hverts ▸ hu
    obtain ⟨j, rfl⟩ := hverts ▸ hv
    have htr : ∀ a b : Fin m, Relation.ReflTransGen (cycAdj m) a b →
        L.oneSkeleton.Reachable (c a) (c b) := fun a _ h ↦
      h.rec (SimpleGraph.Reachable.refl (c a)) fun _ hs ih ↦ ih.trans ((hadj _ _).mpr hs).reachable
    exact (htr ⟨0, hm0⟩ i (cycAdj_reachable_zero hm i.val i.isLt)).symm.trans
      (htr ⟨0, hm0⟩ j (cycAdj_reachable_zero hm j.val j.isLt))
  · intro v hv
    obtain ⟨i, rfl⟩ := hverts ▸ hv
    have hset : {w : ι | L.oneSkeleton.Adj (c i) w} = {c (cycNext hm0 i), c (cycPrev hm0 i)} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · obtain ⟨j, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hw
        rcases (cycAdj_iff_eq_next_or_prev hm0 i j).mp ((hadj i j).mp hw) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hw with rfl | rfl
        · exact (hadj i _).mpr ((cycAdj_iff_eq_next_or_prev hm0 i _).mpr (Or.inl rfl))
        · exact (hadj i _).mpr ((cycAdj_iff_eq_next_or_prev hm0 i _).mpr (Or.inr rfl))
    rw [hset, Set.ncard_pair (hc_inj.ne (cycNext_ne_cycPrev hm i))]

/-- Every link cycle `L` admits a cyclic enumeration `c : Fin m → ι` of its active vertices
with `m = L.vertices.ncard ≥ 3`. -/
theorem IsLinkCycle.exists_cyclic_enum {L : PreAbstractSimplicialComplex ι} (hL : L.IsLinkCycle) :
    ∃ (c : Fin L.vertices.ncard → ι), Function.Injective c ∧ L.vertices = Set.range c ∧
      ∀ i j, L.oneSkeleton.Adj (c i) (c j) ↔ cycAdj L.vertices.ncard i j := by
  classical
  obtain ⟨hfin, -, hne_bot, hconn, hdeg⟩ := isLinkCycle_iff.mp hL
  have h3 : 3 ≤ L.vertices.ncard := hL.three_le_ncard_vertices
  have hother : ∀ u v, u ∈ L.vertices → L.oneSkeleton.Adj u v →
      ∃ w, L.oneSkeleton.Adj u w ∧ w ≠ v ∧
        ∀ x, L.oneSkeleton.Adj u x ↔ x = v ∨ x = w := by
    intro u v hu huv
    have h2 : ({w : ι | L.oneSkeleton.Adj u w}).ncard = 2 := hdeg u hu
    obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp h2
    have hvm : v ∈ ({a, b} : Set ι) := hset ▸ huv
    have hiff : ∀ x, L.oneSkeleton.Adj u x ↔ x = a ∨ x = b := fun x ↦ by
      have : x ∈ {w : ι | L.oneSkeleton.Adj u w} ↔ x ∈ ({a, b} : Set ι) := by rw [hset]
      simpa using this
    rcases hvm with rfl | hvb
    · exact ⟨b, (hiff b).mpr (Or.inr rfl), hab.symm, hiff⟩
    · rw [Set.mem_singleton_iff] at hvb; subst hvb
      exact ⟨a, (hiff a).mpr (Or.inl rfl), hab, fun x ↦ by rw [hiff x, or_comm]⟩
  obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hne_bot
  obtain ⟨v₁, hv₀₁⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdeg v₀ hv₀]; decide :
    ({w : ι | L.oneSkeleton.Adj v₀ w}).ncard ≠ 0)
  let step : ι × ι → ι × ι := fun p ↦
    if h : p.2 ∈ L.vertices ∧ L.oneSkeleton.Adj p.2 p.1 then
      (p.2, (hother p.2 p.1 h.1 h.2).choose)
    else p
  let walk : ℕ → ι × ι := fun n ↦ Nat.rec (v₀, v₁) (fun _ p ↦ step p) n
  have hwalk : ∀ n, (walk n).1 ∈ L.vertices ∧ (walk n).2 ∈ L.vertices ∧
      L.oneSkeleton.Adj (walk n).1 (walk n).2 := by
    intro n; induction n with
    | zero => exact ⟨hv₀, mem_vertices_of_oneSkeleton_adj hv₀₁, hv₀₁⟩
    | succ n ih =>
      have hcond : (walk n).2 ∈ L.vertices ∧ L.oneSkeleton.Adj (walk n).2 (walk n).1 :=
        ⟨ih.2.1, ih.2.2.symm⟩
      have hspec := (hother (walk n).2 (walk n).1 hcond.1 hcond.2).choose_spec
      change (step (walk n)).1 ∈ L.vertices ∧ (step (walk n)).2 ∈ L.vertices ∧
        L.oneSkeleton.Adj (step (walk n)).1 (step (walk n)).2
      simp only [step, dite_eq_left hcond]
      exact ⟨ih.2.1, mem_vertices_of_oneSkeleton_adj hspec.1, hspec.1⟩
  let f : ℕ → ι := fun n ↦ (walk n).1
  have hf_mem : ∀ n, f n ∈ L.vertices := fun n ↦ (hwalk n).1
  have hf_succ : ∀ n, f (n + 1) = (walk n).2 := fun n ↦ by
    have hcond : (walk n).2 ∈ L.vertices ∧ L.oneSkeleton.Adj (walk n).2 (walk n).1 :=
      ⟨(hwalk n).2.1, (hwalk n).2.2.symm⟩
    change (step (walk n)).1 = (walk n).2
    simp only [step, dite_eq_left hcond]
  have hf_adj : ∀ n, L.oneSkeleton.Adj (f n) (f (n + 1)) := fun n ↦ by
    rw [hf_succ n]; exact (hwalk n).2.2
  have hf_ne2 : ∀ n, f (n + 2) ≠ f n := fun n ↦ by
    have hcond : (walk n).2 ∈ L.vertices ∧ L.oneSkeleton.Adj (walk n).2 (walk n).1 :=
      ⟨(hwalk n).2.1, (hwalk n).2.2.symm⟩
    have hspec := (hother (walk n).2 (walk n).1 hcond.1 hcond.2).choose_spec
    rw [hf_succ (n + 1)]
    change (step (walk n)).2 ≠ (walk n).1
    simp only [step, dite_eq_left hcond]; exact hspec.2.1
  have hex_rep : ∃ p, 1 ≤ p ∧ ∃ i < p, f i = f p := by
    have _ : Finite L.vertices := hfin
    let _ := Fintype.ofFinite L.vertices
    let g : Fin (Fintype.card L.vertices + 1) → L.vertices := fun k ↦ ⟨f k.val, hf_mem k.val⟩
    have hnot : ¬ Function.Injective g := fun hinj ↦ by
      have := Fintype.card_le_of_injective g hinj; rw [Fintype.card_fin] at this; omega
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    have hfeq : f a.val = f b.val := congrArg Subtype.val hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val, by omega, a.val, hlt, hfeq⟩
    · exact ⟨a.val, by omega, b.val, hgt, hfeq.symm⟩
  let p := Nat.find hex_rep
  have hp_spec : 1 ≤ p ∧ ∃ i < p, f i = f p := Nat.find_spec hex_rep
  have hp_min : ∀ q, 1 ≤ q → q < p → ∀ j < q, f j ≠ f q := fun q hq1 hqp j hj hjeq ↦
    Nat.find_min hex_rep hqp ⟨hq1, j, hj, hjeq⟩
  obtain ⟨i, hip, hifp⟩ := hp_spec.2
  have hi0 : i = 0 := by
    by_contra hi_ne
    have ha1 : L.oneSkeleton.Adj (f i) (f (i - 1)) := by
      have h := (hf_adj (i - 1)).symm; rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
    have ha2 : L.oneSkeleton.Adj (f i) (f (i + 1)) := hf_adj i
    have ha3 : L.oneSkeleton.Adj (f i) (f (p - 1)) := by
      rw [hifp]; have h := (hf_adj (p - 1)).symm; rwa [Nat.sub_add_cancel hp_spec.1] at h
    have hne12 : f (i - 1) ≠ f (i + 1) := by
      have h := hf_ne2 (i - 1)
      have heq : i - 1 + 2 = i + 1 := by omega
      rw [heq] at h; exact h.symm
    have hne13 : f (i - 1) ≠ f (p - 1) :=
      hp_min (p - 1) (by omega) (by omega) (i - 1) (by omega)
    have hne23 : f (i + 1) ≠ f (p - 1) := by
      rcases lt_trichotomy (i + 1) (p - 1) with hlt | heq | hgt
      · exact hp_min (p - 1) (by omega) (by omega) (i + 1) hlt
      · intro _; have h2 := hf_ne2 i
        have hp2 : i + 2 = p := by omega
        rw [hp2] at h2; exact h2 hifp.symm
      · have hip1 : i + 1 = p := by omega
        rw [hip1, ← hifp]
        exact fun h ↦ L.oneSkeleton.loopless.irrefl (f i) (h ▸ ha3)
    obtain ⟨w, -, -, hall⟩ := hother (f i) (f (i - 1)) (hf_mem i) ha1
    have h2 := ((hall (f (i + 1))).mp ha2).resolve_left hne12.symm
    have h3 := ((hall (f (p - 1))).mp ha3).resolve_left hne13.symm
    exact hne23 (h2.trans h3.symm)
  subst hi0
  have hp3 : 3 ≤ p := by
    by_contra hlt
    have hp12 : p = 1 ∨ p = 2 := by omega
    rcases hp12 with hp1 | hp2
    · rw [hp1] at hifp; exact L.oneSkeleton.loopless.irrefl (f 0) (hifp ▸ hf_adj 0)
    · rw [hp2] at hifp; exact hf_ne2 0 hifp.symm
  have hf_inj : ∀ a b : Fin p, f a.val = f b.val → a = b := fun a b hab ↦ by
    apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hp_min b.val (by omega) b.isLt a.val hlt hab
    · exact hp_min a.val (by omega) a.isLt b.val hgt hab.symm
  have hnb_eq : ∀ a : Fin p, ∀ w, L.oneSkeleton.Adj (f a.val) w ↔
      w = f (cycNext (by omega : 0 < p) a).val ∨ w = f (cycPrev (by omega : 0 < p) a).val := by
    intro a w
    have h1 : L.oneSkeleton.Adj (f a.val) (f (cycNext (by omega : 0 < p) a).val) := by
      simp only [cycNext_val]
      by_cases hlast : a.val + 1 = p
      · rw [hlast, Nat.mod_self, hifp]; have h := hf_adj a.val; rwa [hlast] at h
      · rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < p)]; exact hf_adj a.val
    have h2 : L.oneSkeleton.Adj (f a.val) (f (cycPrev (by omega : 0 < p) a).val) := by
      simp only [cycPrev_val]
      by_cases ha0 : a.val = 0
      · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p), hifp]
        have h := (hf_adj (p - 1)).symm; rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
      · have heq : a.val + p - 1 = (a.val - 1) + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - 1 < p)]
        have h := (hf_adj (a.val - 1)).symm; rwa [Nat.sub_add_cancel (by omega : 1 ≤ a.val)] at h
    have hne : f (cycNext (by omega : 0 < p) a).val ≠ f (cycPrev (by omega : 0 < p) a).val :=
      fun heq ↦ cycNext_ne_cycPrev hp3 a (hf_inj _ _ heq)
    obtain ⟨u, -, -, hall⟩ := hother (f a.val) (f (cycNext (by omega : 0 < p) a).val)
      (hf_mem a.val) h1
    have hu : f (cycPrev (by omega : 0 < p) a).val = u := ((hall _).mp h2).resolve_left hne.symm
    rw [hall, hu]
  let c₀ : Fin p → ι := fun a ↦ f a.val
  have hverts : L.vertices = Set.range c₀ := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (by rintro _ ⟨a, rfl⟩; exact hf_mem a.val)
    have hrt := (SimpleGraph.reachable_iff_reflTransGen (f 0) v).mp (hconn (f 0) (hf_mem 0) v hv)
    clear hv
    induction hrt with
    | refl => exact ⟨⟨0, by omega⟩, rfl⟩
    | tail _ hs ih =>
      obtain ⟨a, ha⟩ := ih
      rw [← ha] at hs
      rcases (hnb_eq a _).mp hs with rfl | rfl
      · exact ⟨cycNext (by omega : 0 < p) a, rfl⟩
      · exact ⟨cycPrev (by omega : 0 < p) a, rfl⟩
  have hpm : p = L.vertices.ncard := by
    rw [hverts, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  let c : Fin L.vertices.ncard → ι := fun i ↦ c₀ (Fin.cast hpm.symm i)
  refine ⟨c, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val (hf_inj _ _ hij)), ?_,
    fun a b ↦ ?_⟩
  · exact hverts.trans (Set.ext fun x ↦
      ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hpm i, by simpa [c] using hi⟩,
       fun ⟨i, hi⟩ ↦ ⟨Fin.cast hpm.symm i, hi⟩⟩)
  · change L.oneSkeleton.Adj (f (Fin.cast hpm.symm a).val) (f (Fin.cast hpm.symm b).val) ↔ _
    rw [hnb_eq (Fin.cast hpm.symm a) _,
      cycAdj_iff_eq_next_or_prev (by omega : 0 < L.vertices.ncard)]
    refine or_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact Fin.ext (by have := congrArg Fin.val (hf_inj _ _ h); simpa [hpm] using this)
    · rw [h]; congr 1; simp [hpm]
    · exact Fin.ext (by have := congrArg Fin.val (hf_inj _ _ h); simpa [hpm] using this)
    · rw [h]; congr 1; simp [hpm]

/-- Every link cycle `L` admits a cyclic enumeration placing any chosen active vertex `b` at `0`. -/
theorem IsLinkCycle.exists_cyclic_enum_at {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) {b : ι} (hb : b ∈ L.vertices) :
    ∃ (c : Fin L.vertices.ncard → ι), Function.Injective c ∧ L.vertices = Set.range c ∧
      (∀ i j, L.oneSkeleton.Adj (c i) (c j) ↔ cycAdj L.vertices.ncard i j) ∧
      c ⟨0, by have := hL.three_le_ncard_vertices; omega⟩ = b := by
  obtain ⟨c₀, hinj, hverts, hadj⟩ := hL.exists_cyclic_enum
  have h3 : 3 ≤ L.vertices.ncard := hL.three_le_ncard_vertices
  obtain ⟨i₀, hi₀⟩ := hverts ▸ hb
  let rot : Fin L.vertices.ncard → Fin L.vertices.ncard := fun i ↦
    ⟨(i.val + i₀.val) % L.vertices.ncard, Nat.mod_lt _ (by omega)⟩
  have hrot_inj : Function.Injective rot := fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    simp only [rot] at hv
    apply Fin.ext
    have hi := i.isLt; have hj := j.isLt; have h0 := i₀.isLt
    by_cases h1 : i.val + i₀.val < L.vertices.ncard <;>
      by_cases h2 : j.val + i₀.val < L.vertices.ncard
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1,
        show j.val + i₀.val = (j.val + i₀.val - L.vertices.ncard) + L.vertices.ncard by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show i.val + i₀.val = (i.val + i₀.val - L.vertices.ncard) + L.vertices.ncard by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [show i.val + i₀.val = (i.val + i₀.val - L.vertices.ncard) + L.vertices.ncard by omega,
        show j.val + i₀.val = (j.val + i₀.val - L.vertices.ncard) + L.vertices.ncard by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hrot_surj : Function.Surjective rot := Finite.injective_iff_surjective.mp hrot_inj
  have hrot_next : ∀ i : Fin L.vertices.ncard,
      ((rot i).val + 1) % L.vertices.ncard =
        (rot ⟨(i.val + 1) % L.vertices.ncard, Nat.mod_lt _ (by omega)⟩).val := fun i ↦ by
    simp only [rot]
    rw [Nat.mod_add_mod, show i.val + i₀.val + 1 = (i.val + 1) + i₀.val by omega, ← Nat.mod_add_mod]
  refine ⟨fun i ↦ c₀ (rot i), hinj.comp hrot_inj, ?_, fun i j ↦ ?_, ?_⟩
  · exact hverts.trans (Set.ext fun x ↦
      ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨i, rfl⟩ := hrot_surj a; exact ⟨i, ha⟩,
       fun ⟨i, hi⟩ ↦ ⟨rot i, hi⟩⟩)
  · rw [hadj, cycAdj_iff, cycAdj_iff]
    constructor
    · rintro (h | h)
      · rw [hrot_next i] at h; exact Or.inl (congrArg Fin.val (hrot_inj (Fin.ext h)))
      · rw [hrot_next j] at h; exact Or.inr (congrArg Fin.val (hrot_inj (Fin.ext h)))
    · rintro (h | h)
      · rw [hrot_next i]
        exact Or.inl (congrArg (fun x : Fin L.vertices.ncard ↦ (rot x).val)
          (Fin.ext (by exact h : j.val = (⟨(i.val + 1) % L.vertices.ncard, _⟩ : Fin _).val)))
      · rw [hrot_next j]
        exact Or.inr (congrArg (fun x : Fin L.vertices.ncard ↦ (rot x).val)
          (Fin.ext (by exact h : i.val = (⟨(j.val + 1) % L.vertices.ncard, _⟩ : Fin _).val)))
  · dsimp only
    have hr0 : rot ⟨0, by omega⟩ = i₀ := Fin.ext (by simp [rot, Nat.mod_eq_of_lt i₀.isLt])
    rw [hr0, hi₀]

end CyclicEnum
end PreAbstractSimplicialComplex

/-! ### 2. `ofTriangles` link helpers and closed-surface edge incidence -/

namespace AbstractSimplicialComplex
section OfTrianglesHelpers

variable {ι : Type*}

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_third_of_card_three [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] : (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  exact ⟨hsub.1, hsub.2, hcσ⟩

/-- For a collection `F` of $2$-simplices covering `ι`, `ofTriangles F hcover` has `F.card`
$2$-simplices. -/
theorem ofTriangles_faceCount_two {F : Finset (Finset ι)}
    (hcover : ∀ v : ι, ∃ t ∈ F, v ∈ t) (h3 : ∀ t ∈ F, t.card = 3) :
    (ofTriangles F hcover).faceCount 2 = F.card := by
  have heq : {σ : Finset ι |
      σ ∈ (ofTriangles F hcover).toPreAbstractSimplicialComplex ∧ σ.card = 3} = ↑F :=
    Set.ext fun σ ↦
    ⟨fun ⟨hmem, hc⟩ ↦ by
      obtain ⟨-, t, htF, hsub⟩ := mem_ofTriangles_iff.mp hmem
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hc, h3 t htF]) ▸ htF,
     fun hσF ↦ ⟨mem_ofTriangles_iff.mpr
       ⟨Finset.card_pos.mp (by rw [h3 σ hσF]; omega), σ, hσF, Finset.Subset.rfl⟩, h3 σ hσF⟩⟩
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset]

/-- Every vertex link of `ofTriangles F hcover` (when all generators have card `3`) is pure
`1`-dim. -/
theorem ofTriangles_vertexLink_isPure_one {F : Finset (Finset ι)}
    (hcover : ∀ v : ι, ∃ t ∈ F, v ∈ t) (h3 : ∀ t ∈ F, t.card = 3) (v : ι) :
    ((ofTriangles F hcover).vertexLink v).IsPure 1 := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨hρne, hvρ, hins⟩ := mem_vertexLink_iff.mp hρ
  obtain ⟨-, t, htF, hsub⟩ := mem_ofTriangles_iff.mp hins
  have hvt : v ∈ t := hsub (Finset.mem_insert_self v ρ)
  have hsub' : ρ ⊆ t.erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxv ↦ hvρ (hxv ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
  exact ⟨t.erase v, mem_vertexLink_iff.mpr ⟨hρne.mono hsub', Finset.notMem_erase v t,
    mem_ofTriangles_iff.mpr ⟨Finset.insert_nonempty v _, t, htF,
      by rw [Finset.insert_erase hvt]⟩⟩, hsub', by rw [Finset.card_erase_of_mem hvt, h3 t htF]⟩

/-- Active vertices of `(ofTriangles F hcover).vertexLink v`. -/
theorem ofTriangles_vertexLink_mem_vertices {F : Finset (Finset ι)}
    (hcover : ∀ v : ι, ∃ t ∈ F, v ∈ t) (v w : ι) :
    w ∈ ((ofTriangles F hcover).vertexLink v).vertices ↔ w ≠ v ∧ ∃ t ∈ F, v ∈ t ∧ w ∈ t := by
  classical
  rw [mem_vertices_vertexLink_iff, oneSkeleton_adj, mem_ofTriangles_iff]
  simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, ne_comm]

/-- Adjacency in the $1$-skeleton of `(ofTriangles F hcover).vertexLink v`. -/
theorem ofTriangles_vertexLink_adj {F : Finset (Finset ι)}
    (hcover : ∀ v : ι, ∃ t ∈ F, v ∈ t) (v u w : ι) :
    ((ofTriangles F hcover).vertexLink v).oneSkeleton.Adj u w ↔
      u ≠ w ∧ v ≠ u ∧ v ≠ w ∧ ∃ t ∈ F, v ∈ t ∧ u ∈ t ∧ w ∈ t := by
  classical
  rw [oneSkeleton_vertexLink_adj_iff, mem_ofTriangles_iff]
  simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

/-- In a closed surface triangulation, every edge `{u, v}` is contained in exactly two triangles. -/
theorem IsClosedSurfaceTriangulation.exists_two_triangles_of_edge [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) {u v : ι}
    (huv : K.oneSkeleton.Adj u v) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ≠ u ∧ w₁ ≠ v ∧ w₂ ≠ u ∧ w₂ ≠ v ∧
      ({u, v, w₁} : Finset ι) ∈ K ∧ ({u, v, w₂} : Finset ι) ∈ K ∧
      ∀ t : Finset ι, t ∈ K → t.card = 3 → ({u, v} : Finset ι) ⊆ t →
        t = {u, v, w₁} ∨ t = {u, v, w₂} := by
  have huv_ne : u ≠ v := huv.ne
  have hcyc := isInteriorVertex_iff.mp (hK.isInteriorVertex u)
  have hv_lk : v ∈ (K.vertexLink u).vertices := mem_vertices_vertexLink_iff.mpr huv
  have h2 := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hcyc).2.2.2.2 v hv_lk
  obtain ⟨w₁, w₂, hwne, hset⟩ := Set.ncard_eq_two.mp h2
  have hw_iff : ∀ w, (K.vertexLink u).oneSkeleton.Adj v w ↔ w = w₁ ∨ w = w₂ := fun w ↦ by
    have : w ∈ {x | (K.vertexLink u).oneSkeleton.Adj v x} ↔ w ∈ ({w₁, w₂} : Set ι) := by rw [hset]
    simpa using this
  obtain ⟨hvw₁, -, huw₁, hm₁⟩ := oneSkeleton_vertexLink_adj_iff.mp ((hw_iff w₁).mpr (Or.inl rfl))
  obtain ⟨hvw₂, -, huw₂, hm₂⟩ := oneSkeleton_vertexLink_adj_iff.mp ((hw_iff w₂).mpr (Or.inr rfl))
  refine ⟨w₁, w₂, hwne, huw₁.symm, hvw₁.symm, huw₂.symm, hvw₂.symm, hm₁, hm₂,
    fun t htK htc hsub ↦ ?_⟩
  obtain ⟨w, hwu, hwv, hteq⟩ := exists_third_of_card_three huv_ne hsub htc
  have hadj : (K.vertexLink u).oneSkeleton.Adj v w :=
    oneSkeleton_vertexLink_adj_iff.mpr ⟨hwv.symm, huv_ne, hwu.symm, hteq ▸ htK⟩
  rcases (hw_iff w).mp hadj with rfl | rfl
  · exact Or.inl hteq.symm
  · exact Or.inr hteq.symm

/-- A wheel of `r ≥ 3` triangles `{a', φ i, φ (i + 1)}` around `a'` makes the vertex link of `a'`
in `ofTriangles F hcover` a link cycle. -/
theorem ofTriangles_vertexLink_isLinkCycle_of_wheel [DecidableEq ι] {F : Finset (Finset ι)}
    (hcover : ∀ v : ι, ∃ t ∈ F, v ∈ t) (h3 : ∀ t ∈ F, t.card = 3) {a' : ι} {r : ℕ} (hr : 3 ≤ r)
    (φ : Fin r → ι) (hφ_inj : Function.Injective φ) (hφ_ne : ∀ i, φ i ≠ a')
    (hwheel : ∀ t : Finset ι, (t ∈ F ∧ a' ∈ t) ↔
      ∃ i : Fin r, t = {a', φ i, φ (PreAbstractSimplicialComplex.cycNext (by omega) i)}) :
    ((ofTriangles F hcover).vertexLink a').IsLinkCycle := by
  have hr0 : 0 < r := by omega
  refine PreAbstractSimplicialComplex.isLinkCycle_of_cyclic_enum hr
    (ofTriangles_vertexLink_isPure_one hcover h3 a') φ hφ_inj ?_ ?_
  · ext w; rw [ofTriangles_vertexLink_mem_vertices]
    constructor
    · rintro ⟨hwa, t, htF, ha't, hwt⟩
      obtain ⟨i, rfl⟩ := (hwheel t).mp ⟨htF, ha't⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
      rcases hwt.resolve_left hwa with rfl | rfl
      · exact ⟨i, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨hφ_ne i, {a', φ i, φ (PreAbstractSimplicialComplex.cycNext hr0 i)},
        ((hwheel _).mpr ⟨i, rfl⟩).1, by simp, by simp⟩
  · intro i j
    rw [ofTriangles_vertexLink_adj, PreAbstractSimplicialComplex.cycAdj_iff_eq_next_or_prev hr0]
    have hmem_tri : ∀ (l x : Fin r),
        φ x ∈ ({a', φ l, φ (PreAbstractSimplicialComplex.cycNext hr0 l)} : Finset ι) ↔
          x = l ∨ x = PreAbstractSimplicialComplex.cycNext hr0 l := fun l x ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_ne x, false_or, hφ_inj.eq_iff]
    constructor
    · rintro ⟨hij, -, -, t, htF, ha't, hit, hjt⟩
      obtain ⟨l, rfl⟩ := (hwheel t).mp ⟨htF, ha't⟩
      rcases (hmem_tri l i).mp hit with h1 | h1 <;> rcases (hmem_tri l j).mp hjt with h2 | h2
      · exact absurd (congrArg φ (h1.trans h2.symm)) hij
      · exact Or.inl (h1 ▸ h2)
      · refine Or.inr ?_
        have hstep : i = PreAbstractSimplicialComplex.cycNext hr0 j := h2 ▸ h1
        rw [hstep, PreAbstractSimplicialComplex.cycPrev_cycNext]
      · exact absurd (congrArg φ (h1.trans h2.symm)) hij
    · rintro (rfl | rfl)
      · have hne : i ≠ PreAbstractSimplicialComplex.cycNext hr0 i := fun he ↦ by
          have hv := congrArg Fin.val he; simp only [PreAbstractSimplicialComplex.cycNext_val] at hv
          by_cases h1 : i.val + 1 < r
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [show i.val + 1 = r by omega, Nat.mod_self] at hv; omega
        exact ⟨hφ_inj.ne hne, (hφ_ne i).symm, (hφ_ne _).symm, _, ((hwheel _).mpr ⟨i, rfl⟩).1,
          by simp, by simp, by simp⟩
      · have hne : i ≠ PreAbstractSimplicialComplex.cycPrev hr0 i := fun he ↦ by
          have h' := congrArg (PreAbstractSimplicialComplex.cycNext hr0) he
          rw [PreAbstractSimplicialComplex.cycNext_cycPrev] at h'
          have hv := congrArg Fin.val h'; simp only [PreAbstractSimplicialComplex.cycNext_val] at hv
          by_cases h1 : i.val + 1 < r
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [show i.val + 1 = r by omega, Nat.mod_self] at hv; omega
        let l := PreAbstractSimplicialComplex.cycPrev hr0 i
        refine ⟨hφ_inj.ne hne, (hφ_ne i).symm, (hφ_ne l).symm, _, ((hwheel _).mpr ⟨l, rfl⟩).1,
          by simp, ?_, by simp [l]⟩
        have hnl : PreAbstractSimplicialComplex.cycNext hr0 l = i :=
          PreAbstractSimplicialComplex.cycNext_cycPrev hr0 i
        simp [hnl]

/-- If `F` covers `ι` and any two triangles in `F` are connected by a chain of overlapping
triangles, then `(ofTriangles F hcover).oneSkeleton` is connected. -/
theorem ofTriangles_connected_of_overlap [DecidableEq ι] {F : Finset (Finset ι)}
    (hcover : ∀ v : ι, ∃ t ∈ F, v ∈ t) (hne : Nonempty ι)
    (hchain : ∀ t₁ ∈ F, ∀ t₂ ∈ F,
      Relation.ReflTransGen (fun s₁ s₂ : Finset ι ↦ s₁ ∈ F ∧ s₂ ∈ F ∧ (s₁ ∩ s₂).Nonempty) t₁ t₂) :
    (ofTriangles F hcover).oneSkeleton.Connected := by
  have hsame : ∀ t ∈ F, ∀ x ∈ t, ∀ y ∈ t, (ofTriangles F hcover).oneSkeleton.Reachable x y := by
    intro t ht x hx y hy
    by_cases hxy : x = y
    · exact hxy ▸ SimpleGraph.Reachable.refl x
    · exact SimpleGraph.Adj.reachable (oneSkeleton_adj.mpr ⟨hxy, mem_ofTriangles_iff.mpr
        ⟨Finset.insert_nonempty x {y}, t, ht, by simp [Finset.insert_subset_iff, hx, hy]⟩⟩)
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨t₁, ht₁, hu⟩ := hcover u
  obtain ⟨t₂, ht₂, hv⟩ := hcover v
  have hrt := hchain t₁ ht₁ t₂ ht₂
  suffices ∀ s, Relation.ReflTransGen
      (fun s₁ s₂ : Finset ι ↦ s₁ ∈ F ∧ s₂ ∈ F ∧ (s₁ ∩ s₂).Nonempty) t₁ s →
      ∀ w ∈ s, (ofTriangles F hcover).oneSkeleton.Reachable u w from this t₂ hrt v hv
  intro s hs; induction hs with
  | refl => intro w hw; exact hsame t₁ ht₁ u hu w hw
  | tail _ hstep ih =>
    intro w hw
    obtain ⟨hs₁, hs₂, x, hx⟩ := hstep
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    exact (ih x hx₁).trans (hsame _ hs₂ x hx₂ w hw)

/-! ### 3. Half-star decomposition at a corner of a nonfacial triangle -/

private structure CornerHalfStar [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (a b c : ι) where
  m : ℕ
  hm : 4 ≤ m
  enum : Fin m → ι
  enum_inj : Function.Injective enum
  enum_verts : (K.vertexLink a).vertices = Set.range enum
  enum_adj : ∀ i j, (K.vertexLink a).oneSkeleton.Adj (enum i) (enum j) ↔
    PreAbstractSimplicialComplex.cycAdj m i j
  k : Fin m
  hk_lo : 2 ≤ k.val
  hk_hi : k.val + 2 ≤ m
  enum_zero : enum ⟨0, by omega⟩ = b
  enum_k : enum k = c

private lemma exists_cornerHalfStar [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {a b c : ι} (hnf : K.IsNonfacialTriangle a b c) :
    Nonempty (CornerHalfStar K a b c) := by
  obtain ⟨-, hbc, -, hadj_ab, -, hadj_ac, hnot⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  have hcyc := isInteriorVertex_iff.mp (hK.isInteriorVertex a)
  obtain ⟨e, he_inj, he_verts, he_adj, he0⟩ :=
    hcyc.exists_cyclic_enum_at (mem_vertices_vertexLink_iff.mpr hadj_ab)
  have h3 := hcyc.three_le_ncard_vertices
  obtain ⟨k, hk⟩ := he_verts ▸ mem_vertices_vertexLink_iff.mpr hadj_ac
  have hna : ¬ (K.vertexLink a).oneSkeleton.Adj b c := fun h ↦
    hnot (oneSkeleton_vertexLink_adj_iff.mp h).2.2.2
  have hk_ne0 : k.val ≠ 0 := fun h0 ↦ hbc (he0.symm.trans ((congrArg e (Fin.ext h0)).symm.trans hk))
  have hk_ne1 : k.val ≠ 1 := fun h1 ↦ hna (by
    rw [← he0, ← hk, he_adj, PreAbstractSimplicialComplex.cycAdj_iff]
    exact Or.inl (by simp only [h1, zero_add]; exact (Nat.mod_eq_of_lt (by omega)).symm))
  have hk_nem1 : k.val + 1 ≠ (K.vertexLink a).vertices.ncard := fun hm1 ↦ hna (by
    rw [← he0, ← hk, he_adj, PreAbstractSimplicialComplex.cycAdj_iff]
    exact Or.inr (by simp [hm1]))
  have hm4 : 4 ≤ (K.vertexLink a).vertices.ncard := by omega
  exact ⟨⟨(K.vertexLink a).vertices.ncard, hm4, e, he_inj, he_verts, he_adj, k,
    by omega, by omega, he0, hk⟩⟩

namespace CornerHalfStar

variable [DecidableEq ι] {K : AbstractSimplicialComplex ι} {a b c : ι}

private lemma hm0 (H : CornerHalfStar K a b c) : 0 < H.m := by have := H.hm; omega

private lemma enum_ne_a (H : CornerHalfStar K a b c) (i : Fin H.m) : H.enum i ≠ a := fun h ↦ by
  have hmem : H.enum i ∈ (K.vertexLink a).vertices := H.enum_verts ▸ Set.mem_range_self i
  have hadj : K.oneSkeleton.Adj a (H.enum i) := mem_vertices_vertexLink_iff.mp hmem
  rw [h] at hadj; exact K.oneSkeleton.loopless.irrefl a hadj

private def triAt (H : CornerHalfStar K a b c) (i : Fin H.m) : Finset ι :=
  {a, H.enum i, H.enum (PreAbstractSimplicialComplex.cycNext H.hm0 i)}

private lemma triAt_mem (H : CornerHalfStar K a b c) (i : Fin H.m) : H.triAt i ∈ K :=
  (oneSkeleton_vertexLink_adj_iff.mp ((H.enum_adj i _).mpr
    (PreAbstractSimplicialComplex.cycAdj_iff.mpr
      (Or.inl (PreAbstractSimplicialComplex.cycNext_val H.hm0 i))))).2.2.2

private lemma triAt_card (H : CornerHalfStar K a b c) (i : Fin H.m) : (H.triAt i).card = 3 := by
  obtain ⟨h1, h2, h3, -⟩ := oneSkeleton_vertexLink_adj_iff.mp ((H.enum_adj i _).mpr
    (PreAbstractSimplicialComplex.cycAdj_iff.mpr
      (Or.inl (PreAbstractSimplicialComplex.cycNext_val H.hm0 i))))
  exact card_triple h2 h3 h1

private def triCell (H : CornerHalfStar K a b c) (i : Fin H.m) :
    {t : Finset ι // t ∈ K ∧ t.card = 3} :=
  ⟨H.triAt i, H.triAt_mem i, H.triAt_card i⟩

private lemma triAt_inj (H : CornerHalfStar K a b c) {i₁ i₂ : Fin H.m}
    (heq : H.triAt i₁ = H.triAt i₂) : i₁ = i₂ := by
  have hm1 : H.enum i₁ ∈ H.triAt i₂ := heq ▸ by simp [triAt]
  have hm2 : H.enum (PreAbstractSimplicialComplex.cycNext H.hm0 i₁) ∈ H.triAt i₂ :=
    heq ▸ by simp [triAt]
  simp only [triAt, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h | h | h
  · exact (H.enum_ne_a i₁ h).elim
  · exact H.enum_inj h
  · have hi1 := H.enum_inj h
    rcases hm2 with h' | h' | h'
    · exact (H.enum_ne_a _ h').elim
    · have hi2 := H.enum_inj h'
      have hv1 := congrArg Fin.val hi1; have hv2 := congrArg Fin.val hi2
      simp only [PreAbstractSimplicialComplex.cycNext_val] at hv1 hv2
      have hm := H.hm; have := i₁.isLt; have := i₂.isLt
      by_cases h1 : i₁.val + 1 < H.m <;> by_cases h2 : i₂.val + 1 < H.m
      · rw [Nat.mod_eq_of_lt h1] at hv2; rw [Nat.mod_eq_of_lt h2] at hv1; omega
      · rw [Nat.mod_eq_of_lt h1] at hv2
        rw [show i₂.val + 1 = H.m by omega, Nat.mod_self] at hv1; omega
      · rw [show i₁.val + 1 = H.m by omega, Nat.mod_self] at hv2
        rw [Nat.mod_eq_of_lt h2] at hv1; omega
      · omega
    · have hne : PreAbstractSimplicialComplex.cycNext H.hm0 i₁ ≠ i₁ := fun he ↦ by
        have hv := congrArg Fin.val he; simp only [PreAbstractSimplicialComplex.cycNext_val] at hv
        have hm := H.hm; have := i₁.isLt
        by_cases h1 : i₁.val + 1 < H.m
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show i₁.val + 1 = H.m by omega, Nat.mod_self] at hv; omega
      exact (hne (H.enum_inj (h'.trans h.symm))).elim

private lemma exists_unique_triAt (H : CornerHalfStar K a b c)
    {t : Finset ι} (htK : t ∈ K) (htc : t.card = 3) (ha : a ∈ t) :
    ∃! i : Fin H.m, t = H.triAt i := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem ha, htc]; omega : 0 < (t.erase a).card)
  have hua : u ≠ a := Finset.ne_of_mem_erase hu
  have hut : u ∈ t := Finset.mem_of_mem_erase hu
  obtain ⟨w, hwa, hwu, hteq⟩ := exists_third_of_card_three hua.symm
    (by simp [Finset.insert_subset_iff, ha, hut]) htc
  have hadj : (K.vertexLink a).oneSkeleton.Adj u w :=
    oneSkeleton_vertexLink_adj_iff.mpr ⟨hwu.symm, hua.symm, hwa.symm, hteq ▸ htK⟩
  obtain ⟨i, rfl⟩ := H.enum_verts ▸
    PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj.symm
  obtain ⟨j, rfl⟩ := H.enum_verts ▸
    PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj hadj
  rcases (PreAbstractSimplicialComplex.cycAdj_iff_eq_next_or_prev H.hm0 i j).mp
      ((H.enum_adj i j).mp hadj) with rfl | rfl
  · exact ⟨i, hteq.symm, fun i' hi' ↦ H.triAt_inj (hi'.symm.trans hteq.symm)⟩
  · have htri : t = H.triAt (PreAbstractSimplicialComplex.cycPrev H.hm0 i) := by
      rw [← hteq]; unfold triAt; rw [PreAbstractSimplicialComplex.cycNext_cycPrev, Finset.pair_comm]
    exact ⟨PreAbstractSimplicialComplex.cycPrev H.hm0 i, htri,
      fun i' hi' ↦ H.triAt_inj (hi'.symm.trans htri)⟩

private noncomputable def sideOf (H : CornerHalfStar K a b c)
    (t : {t : Finset ι // t ∈ K ∧ t.card = 3}) : Bool :=
  if h : a ∈ t.val then decide ((H.exists_unique_triAt t.property.1 t.property.2 h).choose.val ≥
      H.k.val)
  else false

private lemma sideOf_triCell (H : CornerHalfStar K a b c) (i : Fin H.m) :
    H.sideOf (H.triCell i) = decide (i.val ≥ H.k.val) := by
  have ha : a ∈ (H.triCell i).val := by simp [triCell, triAt]
  simp only [sideOf, dite_eq_left ha]
  rw [((H.exists_unique_triAt (H.triCell i).property.1
      (H.triCell i).property.2 ha).choose_spec.2 i rfl).symm]

private def stepRel (K : AbstractSimplicialComplex ι) (a b c : ι)
    (s₁ s₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}) : Prop :=
  ∃ u, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ ({a, u} : Finset ι) ⊆ s₁.val ∧ ({a, u} : Finset ι) ⊆ s₂.val

private lemma stepRel_symm {s₁ s₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}}
    (h : stepRel K a b c s₁ s₂) : stepRel K a b c s₂ s₁ :=
  let ⟨u, h1, h2, h3, h4, h5⟩ := h; ⟨u, h1, h2, h3, h5, h4⟩

private lemma rt_stepRel_symm {s₁ s₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}}
    (h : Relation.ReflTransGen (stepRel K a b c) s₁ s₂) :
    Relation.ReflTransGen (stepRel K a b c) s₂ s₁ :=
  h.rec .refl fun _ hs ih ↦ (Relation.ReflTransGen.single (stepRel_symm hs)).trans ih

private lemma side_false_chain (H : CornerHalfStar K a b c) :
    ∀ n (hn : n < H.m), n < H.k.val →
      Relation.ReflTransGen (stepRel K a b c) (H.triCell ⟨0, H.hm0⟩) (H.triCell ⟨n, hn⟩) := by
  intro n; induction n with
  | zero => intro _ _; exact .refl
  | succ n ih =>
    intro hn hnk
    let j : Fin H.m := ⟨n, by omega⟩; let j1 : Fin H.m := ⟨n + 1, hn⟩
    have hj1_eq : PreAbstractSimplicialComplex.cycNext H.hm0 j = j1 :=
      Fin.ext (by simp [j, j1, Nat.mod_eq_of_lt hn])
    refine (ih (by omega) (by omega)).tail ⟨H.enum j1, H.enum_ne_a j1,
      fun h ↦ by have := H.enum_inj (h.trans H.enum_zero.symm); simp [j1] at this,
      fun h ↦ by
        have := congrArg Fin.val (H.enum_inj (h.trans H.enum_k.symm)); simp [j1] at this; omega,
      ?_, ?_⟩
    · change ({a, H.enum j1} : Finset ι) ⊆ H.triAt j
      rw [← hj1_eq]; simp [triAt, Finset.insert_subset_iff]
    · change ({a, H.enum j1} : Finset ι) ⊆ H.triAt j1
      simp [triAt, Finset.insert_subset_iff]

private lemma side_true_chain (H : CornerHalfStar K a b c) :
    ∀ d : ℕ, ∀ (hd : H.k.val + d < H.m),
      Relation.ReflTransGen (stepRel K a b c) (H.triCell H.k) (H.triCell ⟨H.k.val + d, hd⟩) := by
  intro d; induction d with
  | zero => intro hd; exact .refl
  | succ d ih =>
    intro hd
    let j : Fin H.m := ⟨H.k.val + d, by omega⟩; let j1 : Fin H.m := ⟨H.k.val + d + 1, hd⟩
    have hj1_eq : PreAbstractSimplicialComplex.cycNext H.hm0 j = j1 :=
      Fin.ext (by
        simp only [PreAbstractSimplicialComplex.cycNext_val, j, j1]; exact Nat.mod_eq_of_lt hd)
    refine (ih (by omega)).tail ⟨H.enum j1, H.enum_ne_a j1,
      fun h ↦ by
        have := congrArg Fin.val (H.enum_inj (h.trans H.enum_zero.symm)); simp [j1] at this,
      fun h ↦ by
        have := congrArg Fin.val (H.enum_inj (h.trans H.enum_k.symm)); simp [j1] at this; omega,
      ?_, ?_⟩
    · change ({a, H.enum j1} : Finset ι) ⊆ H.triAt j
      rw [← hj1_eq]; simp [triAt, Finset.insert_subset_iff]
    · change ({a, H.enum j1} : Finset ι) ⊆ H.triAt j1
      simp [triAt, Finset.insert_subset_iff]

private lemma chain_of_same_side (H : CornerHalfStar K a b c)
    {t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}} (h1 : a ∈ t₁.val) (h2 : a ∈ t₂.val)
    (hs : H.sideOf t₁ = H.sideOf t₂) : Relation.ReflTransGen (stepRel K a b c) t₁ t₂ := by
  obtain ⟨i₁, hi₁, _⟩ := H.exists_unique_triAt t₁.property.1 t₁.property.2 h1
  obtain ⟨i₂, hi₂, _⟩ := H.exists_unique_triAt t₂.property.1 t₂.property.2 h2
  have ht₁ : t₁ = H.triCell i₁ := Subtype.ext hi₁; have ht₂ : t₂ = H.triCell i₂ := Subtype.ext hi₂
  subst ht₁ ht₂; rw [H.sideOf_triCell, H.sideOf_triCell] at hs
  by_cases hlt₁ : i₁.val < H.k.val
  · have hlt₂ : i₂.val < H.k.val := by
      have hf : decide (i₁.val ≥ H.k.val) = false := decide_eq_false (by omega)
      rw [hf] at hs; have := of_decide_eq_false hs.symm; omega
    exact (rt_stepRel_symm (H.side_false_chain i₁.val i₁.isLt hlt₁)).trans
      (H.side_false_chain i₂.val i₂.isLt hlt₂)
  · have hge₂ : H.k.val ≤ i₂.val := by
      have ht : decide (i₁.val ≥ H.k.val) = true := decide_eq_true (by omega)
      rw [ht] at hs; exact of_decide_eq_true hs.symm
    have r1 := H.side_true_chain (i₁.val - H.k.val) (by omega)
    have r2 := H.side_true_chain (i₂.val - H.k.val) (by omega)
    rw [show (⟨H.k.val + (i₁.val - H.k.val), by omega⟩ : Fin H.m) = i₁ from
      Fin.ext (Nat.add_sub_of_le (by omega))] at r1
    rw [show (⟨H.k.val + (i₂.val - H.k.val), by omega⟩ : Fin H.m) = i₂ from
      Fin.ext (Nat.add_sub_of_le hge₂)] at r2
    exact (rt_stepRel_symm r1).trans r2

private lemma sideOf_eq_of_shared_noncut_edge (H : CornerHalfStar K a b c)
    {t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}} {u : ι}
    (h1 : a ∈ t₁.val) (h2 : a ∈ t₂.val) (hu1 : u ∈ t₁.val) (hu2 : u ∈ t₂.val)
    (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) : H.sideOf t₁ = H.sideOf t₂ := by
  obtain ⟨i₁, hi₁, _⟩ := H.exists_unique_triAt t₁.property.1 t₁.property.2 h1
  obtain ⟨i₂, hi₂, _⟩ := H.exists_unique_triAt t₂.property.1 t₂.property.2 h2
  have ht₁ : t₁ = H.triCell i₁ := Subtype.ext hi₁; have ht₂ : t₂ = H.triCell i₂ := Subtype.ext hi₂
  subst ht₁ ht₂; rw [H.sideOf_triCell, H.sideOf_triCell]
  simp only [triCell, triAt, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
  have hne0 : ∀ i : Fin H.m, u = H.enum i → i.val ≠ 0 := fun i hi h0 ↦
    hub (hi.trans ((congrArg H.enum (Fin.ext h0)).trans H.enum_zero))
  have hnek : ∀ i : Fin H.m, u = H.enum i → i.val ≠ H.k.val := fun i hi hk ↦
    huc (hi.trans ((congrArg H.enum (Fin.ext hk)).trans H.enum_k))
  rcases hu1.resolve_left hua with h1' | h1' <;> rcases hu2.resolve_left hua with h2' | h2'
  · rw [H.enum_inj (h1'.symm.trans h2')]
  · have hv := congrArg Fin.val (H.enum_inj (h1'.symm.trans h2'))
    simp only [PreAbstractSimplicialComplex.cycNext_val] at hv
    have h0 := hne0 i₁ h1'; have hk := hnek i₁ h1'
    by_cases hlast : i₂.val + 1 = H.m
    · rw [hlast, Nat.mod_self] at hv; exact absurd hv h0
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      by_cases hc1 : i₁.val ≥ H.k.val <;> by_cases hc2 : i₂.val ≥ H.k.val <;>
        simp [hc1, hc2] <;> omega
  · have hv := congrArg Fin.val (H.enum_inj (h2'.symm.trans h1'))
    simp only [PreAbstractSimplicialComplex.cycNext_val] at hv
    have h0 := hne0 i₂ h2'; have hk := hnek i₂ h2'
    by_cases hlast : i₁.val + 1 = H.m
    · rw [hlast, Nat.mod_self] at hv; exact absurd hv h0
    · rw [Nat.mod_eq_of_lt (by omega)] at hv
      by_cases hc1 : i₁.val ≥ H.k.val <;> by_cases hc2 : i₂.val ≥ H.k.val <;>
        simp [hc1, hc2] <;> omega
  · have heq : i₁ = i₂ := by
      have := congrArg (PreAbstractSimplicialComplex.cycPrev H.hm0)
        (H.enum_inj (h1'.symm.trans h2'))
      rwa [PreAbstractSimplicialComplex.cycPrev_cycNext,
        PreAbstractSimplicialComplex.cycPrev_cycNext] at this
    rw [heq]

private lemma ab_triangles (H : CornerHalfStar K a b c) :
    let t₀ := H.triCell ⟨0, H.hm0⟩
    let t₁ := H.triCell ⟨H.m - 1, by have := H.hm; omega⟩
    ({a, b} : Finset ι) ⊆ t₀.val ∧ ({a, b} : Finset ι) ⊆ t₁.val ∧ t₀ ≠ t₁ ∧
      H.sideOf t₀ = false ∧ H.sideOf t₁ = true ∧
      ∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3}, ({a, b} : Finset ι) ⊆ t.val →
          t = t₀ ∨ t = t₁ := by
  have hm := H.hm; have hklo := H.hk_lo; have hkhi := H.hk_hi
  have hnext : PreAbstractSimplicialComplex.cycNext H.hm0 ⟨H.m - 1, by omega⟩ = ⟨0, H.hm0⟩ :=
    Fin.ext (by simp [Nat.sub_add_cancel (by omega : 1 ≤ H.m)])
  refine ⟨by simp [triCell, triAt, Finset.insert_subset_iff, H.enum_zero],
    by simp [triCell, triAt, hnext, Finset.insert_subset_iff, H.enum_zero],
    fun heq ↦ by
      have hv := congrArg Fin.val (H.triAt_inj (congrArg Subtype.val heq)); dsimp only at hv; omega,
    by rw [H.sideOf_triCell]; exact decide_eq_false (by dsimp only; omega),
    by rw [H.sideOf_triCell]; exact decide_eq_true (by dsimp only; omega), fun t hsub ↦ ?_⟩
  obtain ⟨i, hi, _⟩ := H.exists_unique_triAt t.property.1 t.property.2 (hsub (by simp))
  have hbm : b ∈ H.triAt i := hi ▸ hsub (by simp)
  simp only [triAt, Finset.mem_insert, Finset.mem_singleton] at hbm
  rcases hbm.resolve_left (H.enum_zero ▸ H.enum_ne_a ⟨0, H.hm0⟩) with h | h
  · left; exact Subtype.ext
      (hi.trans (congrArg H.triAt (H.enum_inj (h.symm.trans H.enum_zero.symm))))
  · right
    have hv := congrArg Fin.val (H.enum_inj (h.symm.trans H.enum_zero.symm))
    simp only [PreAbstractSimplicialComplex.cycNext_val] at hv
    have him : i = ⟨H.m - 1, by omega⟩ := Fin.ext (by
      by_cases hlast : i.val + 1 = H.m
      · dsimp only; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega)
    exact Subtype.ext (hi.trans (congrArg H.triAt him))

private lemma ac_triangles (H : CornerHalfStar K a b c) :
    let t₀ := H.triCell ⟨H.k.val - 1, by have := H.hm; have := H.hk_hi; omega⟩
    let t₁ := H.triCell H.k
    ({a, c} : Finset ι) ⊆ t₀.val ∧ ({a, c} : Finset ι) ⊆ t₁.val ∧ t₀ ≠ t₁ ∧
      H.sideOf t₀ = false ∧ H.sideOf t₁ = true ∧
      ∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3}, ({a, c} : Finset ι) ⊆ t.val →
          t = t₀ ∨ t = t₁ := by
  have hm := H.hm; have hklo := H.hk_lo; have hkhi := H.hk_hi
  have hnext : PreAbstractSimplicialComplex.cycNext H.hm0 ⟨H.k.val - 1, by omega⟩ = H.k :=
    Fin.ext (by simp [Nat.sub_add_cancel (by omega : 1 ≤ H.k.val), Nat.mod_eq_of_lt H.k.isLt])
  refine ⟨by simp [triCell, triAt, hnext, Finset.insert_subset_iff, H.enum_k],
    by simp [triCell, triAt, Finset.insert_subset_iff, H.enum_k],
    fun heq ↦ by
      have hv := congrArg Fin.val (H.triAt_inj (congrArg Subtype.val heq)); dsimp only at hv; omega,
    by rw [H.sideOf_triCell]; exact decide_eq_false (by dsimp only; omega),
    by rw [H.sideOf_triCell]; exact decide_eq_true (by omega), fun t hsub ↦ ?_⟩
  obtain ⟨i, hi, _⟩ := H.exists_unique_triAt t.property.1 t.property.2 (hsub (by simp))
  have hcm : c ∈ H.triAt i := hi ▸ hsub (by simp)
  simp only [triAt, Finset.mem_insert, Finset.mem_singleton] at hcm
  rcases hcm.resolve_left (H.enum_k ▸ H.enum_ne_a H.k) with h | h
  · right; exact Subtype.ext (hi.trans (congrArg H.triAt (H.enum_inj (h.symm.trans H.enum_k.symm))))
  · left
    have hv := congrArg Fin.val (H.enum_inj (h.symm.trans H.enum_k.symm))
    simp only [PreAbstractSimplicialComplex.cycNext_val] at hv
    have hik : i = ⟨H.k.val - 1, by omega⟩ := Fin.ext (by
      change i.val = H.k.val - 1
      by_cases hlast : i.val + 1 = H.m
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega)
    exact Subtype.ext (hi.trans (congrArg H.triAt hik))

private lemma halfStar_wheel (H : CornerHalfStar K a b c) (s : Bool) :
    ∃ (r : ℕ) (hr : 3 ≤ r) (φ : Fin r → ι), Function.Injective φ ∧ (∀ i, φ i ≠ a) ∧
      ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset ι) = {b, c} ∧
      (∀ t : Finset ι,
        ((∃ tc : {t : Finset ι // t ∈ K ∧ t.card = 3}, t = tc.val ∧ a ∈ tc.val ∧ H.sideOf tc = s) ∨
          t = {a, b, c}) ↔
        ∃ i : Fin r, t = {a, φ i, φ (PreAbstractSimplicialComplex.cycNext (by omega) i)}) := by
  have hm := H.hm; have hklo := H.hk_lo; have hkhi := H.hk_hi
  cases s
  · let r := H.k.val + 1
    have hr : 3 ≤ r := by omega
    have hr0 : 0 < r := by omega
    let φ : Fin r → ι := fun i ↦ H.enum ⟨i.val, by omega⟩
    have hφ_inj : Function.Injective φ := fun i j hij ↦
      Fin.ext (by simpa using congrArg Fin.val (H.enum_inj hij))
    refine ⟨r, hr, φ, hφ_inj, fun i ↦ H.enum_ne_a _,
      by simp [φ, r, H.enum_zero, H.enum_k], fun t ↦ ⟨?_, ?_⟩⟩
    · rintro (⟨tc, rfl, ha, hside⟩ | rfl)
      · obtain ⟨i, hi, _⟩ := H.exists_unique_triAt tc.property.1 tc.property.2 ha
        have htc : tc = H.triCell i := Subtype.ext hi
        rw [htc, H.sideOf_triCell] at hside
        have hik : i.val < H.k.val := by have := of_decide_eq_false hside; omega
        refine ⟨⟨i.val, by omega⟩, hi.trans ?_⟩
        have hne : PreAbstractSimplicialComplex.cycNext H.hm0 i =
            ⟨(PreAbstractSimplicialComplex.cycNext hr0 ⟨i.val, by omega⟩).val, by omega⟩ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < r),
            Nat.mod_eq_of_lt (by omega : i.val + 1 < H.m)])
        simp only [triAt, φ, hne]
      · refine ⟨⟨H.k.val, by omega⟩, ?_⟩
        have hn : PreAbstractSimplicialComplex.cycNext hr0 ⟨H.k.val, by omega⟩ = ⟨0, hr0⟩ :=
          Fin.ext (by simp [r])
        rw [hn]; simp only [φ, H.enum_zero, H.enum_k, Finset.pair_comm]
    · rintro ⟨i, rfl⟩
      by_cases hlast : i.val = H.k.val
      · right
        have hi : i = ⟨H.k.val, by omega⟩ := Fin.ext hlast
        have hn : PreAbstractSimplicialComplex.cycNext hr0 i = ⟨0, hr0⟩ :=
          Fin.ext (by simp [hlast, r])
        rw [hn, hi]; simp only [φ, H.enum_zero, H.enum_k, Finset.pair_comm]
      · left
        have hik : i.val < H.k.val := by omega
        let j : Fin H.m := ⟨i.val, by omega⟩
        have hne : (⟨(PreAbstractSimplicialComplex.cycNext hr0 i).val, by omega⟩ : Fin H.m) =
            PreAbstractSimplicialComplex.cycNext H.hm0 j :=
          Fin.ext (by simp [j, Nat.mod_eq_of_lt (by omega : i.val + 1 < r),
            Nat.mod_eq_of_lt (by omega : i.val + 1 < H.m)])
        refine ⟨H.triCell j, ?_, by simp [triCell, triAt],
          by rw [H.sideOf_triCell]; exact decide_eq_false (by dsimp [j]; omega)⟩
        change _ = H.triAt j; simp only [triAt, φ, j, hne]
  · let r := H.m - H.k.val + 1
    have hr : 3 ≤ r := by omega
    have hr0 : 0 < r := by omega
    let idx : Fin r → Fin H.m := fun i ↦ ⟨(H.k.val + i.val) % H.m, Nat.mod_lt _ H.hm0⟩
    have hidx_inj : Function.Injective idx := fun i j hij ↦ by
      have hv := congrArg Fin.val hij; simp only [idx] at hv
      apply Fin.ext
      by_cases h1 : i.val = H.m - H.k.val <;> by_cases h2 : j.val = H.m - H.k.val
      · omega
      · rw [show H.k.val + i.val = H.m by omega, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : H.k.val + j.val < H.m)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : H.k.val + i.val < H.m),
          show H.k.val + j.val = H.m by omega, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega : H.k.val + i.val < H.m),
          Nat.mod_eq_of_lt (by omega : H.k.val + j.val < H.m)] at hv; omega
    let φ : Fin r → ι := fun i ↦ H.enum (idx i)
    have hφ0 : φ ⟨0, hr0⟩ = c := by
      have h0 : idx ⟨0, hr0⟩ = H.k := Fin.ext (by simp [idx, Nat.mod_eq_of_lt H.k.isLt])
      change H.enum (idx ⟨0, hr0⟩) = c; rw [h0, H.enum_k]
    have hφlast : φ ⟨H.m - H.k.val, by omega⟩ = b := by
      have hl : idx ⟨H.m - H.k.val, by omega⟩ = ⟨0, H.hm0⟩ :=
        Fin.ext (by simp [idx, Nat.add_sub_of_le (by omega : H.k.val ≤ H.m)])
      change H.enum (idx ⟨H.m - H.k.val, by omega⟩) = b; rw [hl, H.enum_zero]
    have hends : ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset ι) = {b, c} := by
      rw [hφ0, show (⟨r - 1, by omega⟩ : Fin r) = ⟨H.m - H.k.val, by omega⟩ from
        Fin.ext (by dsimp only [r]; omega), hφlast, Finset.pair_comm]
    refine ⟨r, hr, φ, H.enum_inj.comp hidx_inj, fun i ↦ H.enum_ne_a _, hends, fun t ↦ ⟨?_, ?_⟩⟩
    · rintro (⟨tc, rfl, ha, hside⟩ | rfl)
      · obtain ⟨i, hi, _⟩ := H.exists_unique_triAt tc.property.1 tc.property.2 ha
        have htc : tc = H.triCell i := Subtype.ext hi
        rw [htc, H.sideOf_triCell] at hside
        have hik : H.k.val ≤ i.val := of_decide_eq_true hside
        let j : Fin r := ⟨i.val - H.k.val, by omega⟩
        refine ⟨j, hi.trans ?_⟩
        have hj_idx : idx j = i := Fin.ext (by
          simp [idx, j, Nat.add_sub_of_le hik, Nat.mod_eq_of_lt i.isLt])
        have hjn : idx (PreAbstractSimplicialComplex.cycNext hr0 j) =
            PreAbstractSimplicialComplex.cycNext H.hm0 i := Fin.ext (by
          simp only [idx, PreAbstractSimplicialComplex.cycNext_val, j]
          rw [Nat.mod_eq_of_lt (by omega : i.val - H.k.val + 1 < r)]
          congr 1; omega)
        simp only [triAt, φ, hj_idx, hjn]
      · refine ⟨⟨H.m - H.k.val, by omega⟩, ?_⟩
        have hn : PreAbstractSimplicialComplex.cycNext hr0 ⟨H.m - H.k.val, by omega⟩ = ⟨0, hr0⟩ :=
          Fin.ext (by simp [r])
        rw [hn, hφlast, hφ0]
    · rintro ⟨i, rfl⟩
      by_cases hlast : i.val = H.m - H.k.val
      · right
        have hi : i = ⟨H.m - H.k.val, by omega⟩ := Fin.ext hlast
        have hn : PreAbstractSimplicialComplex.cycNext hr0 i = ⟨0, hr0⟩ :=
          Fin.ext (by simp [hlast, r])
        rw [hn, hi, hφlast, hφ0]
      · left
        let j : Fin H.m := idx i
        have hjk : H.k.val ≤ j.val := by
          simp only [j, idx, Nat.mod_eq_of_lt (by omega : H.k.val + i.val < H.m)]; omega
        have hjn : idx (PreAbstractSimplicialComplex.cycNext hr0 i) =
            PreAbstractSimplicialComplex.cycNext H.hm0 j := Fin.ext (by
          simp only [idx, j, PreAbstractSimplicialComplex.cycNext_val,
            Nat.mod_eq_of_lt (by omega : i.val + 1 < r),
            Nat.mod_eq_of_lt (by omega : H.k.val + i.val < H.m)]
          congr 1)
        refine ⟨H.triCell j, ?_, by simp [triCell, triAt],
          by rw [H.sideOf_triCell]; exact decide_eq_true hjk⟩
        change _ = H.triAt j; simp only [triAt, φ, j, hjn]

end CornerHalfStar

/-- Splitting the star of corner `a` along a nonfacial triangle `{a, b, c}` in a closed surface
triangulation `K` partitions the triangles incident to `a` into two half-stars (`side = false` and
`side = true`) separated by `{a, b}` and `{a, c}`, each connected across non-`{a, b, c}` edges at
`a` and forming a wheel with `{a, b, c}`. -/
theorem IsClosedSurfaceTriangulation.exists_nonfacialTriangle_halfStar [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) {a b c : ι}
    (hnf : K.IsNonfacialTriangle a b c) :
    ∃ (side : {t : Finset ι // t ∈ K ∧ t.card = 3} → Bool),
      (∀ t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}, a ∈ t₁.val → a ∈ t₂.val →
        side t₁ = side t₂ →
        Relation.ReflTransGen
          (fun s₁ s₂ : {t : Finset ι // t ∈ K ∧ t.card = 3} ↦
            ∃ u, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧
              ({a, u} : Finset ι) ⊆ s₁.val ∧ ({a, u} : Finset ι) ⊆ s₂.val)
          t₁ t₂) ∧
      (∀ (t₁ t₂ : {t : Finset ι // t ∈ K ∧ t.card = 3}) (u : ι),
        a ∈ t₁.val → a ∈ t₂.val → u ∈ t₁.val → u ∈ t₂.val → u ≠ a → u ≠ b → u ≠ c →
        side t₁ = side t₂) ∧
      (∃ t₀ t₁ : {t : Finset ι // t ∈ K ∧ t.card = 3},
        ({a, b} : Finset ι) ⊆ t₀.val ∧ ({a, b} : Finset ι) ⊆ t₁.val ∧ t₀ ≠ t₁ ∧
        side t₀ = false ∧ side t₁ = true ∧
        ∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3}, ({a, b} : Finset ι) ⊆ t.val →
          t = t₀ ∨ t = t₁) ∧
      (∃ t₀ t₁ : {t : Finset ι // t ∈ K ∧ t.card = 3},
        ({a, c} : Finset ι) ⊆ t₀.val ∧ ({a, c} : Finset ι) ⊆ t₁.val ∧ t₀ ≠ t₁ ∧
        side t₀ = false ∧ side t₁ = true ∧
        ∀ t : {t : Finset ι // t ∈ K ∧ t.card = 3}, ({a, c} : Finset ι) ⊆ t.val →
          t = t₀ ∨ t = t₁) ∧
      (∀ s : Bool, ∃ (r : ℕ) (hr : 3 ≤ r) (φ : Fin r → ι),
        Function.Injective φ ∧ (∀ i, φ i ≠ a) ∧
        ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset ι) = {b, c} ∧
        ∀ t : Finset ι,
          ((∃ tc : {t : Finset ι // t ∈ K ∧ t.card = 3}, t = tc.val ∧ a ∈ tc.val ∧ side tc = s) ∨
            t = {a, b, c}) ↔
          ∃ i : Fin r, t = {a, φ i, φ (PreAbstractSimplicialComplex.cycNext (by omega) i)}) := by
  obtain ⟨H⟩ := exists_cornerHalfStar hK hnf
  exact ⟨H.sideOf, fun _ _ h1 h2 hs ↦ H.chain_of_same_side h1 h2 hs,
    fun _ _ _ h1 h2 hu1 hu2 ha hb hc ↦ H.sideOf_eq_of_shared_noncut_edge h1 h2 hu1 hu2 ha hb hc,
    ⟨_, _, H.ab_triangles⟩, ⟨_, _, H.ac_triangles⟩, fun s ↦ H.halfStar_wheel s⟩

/-- The `n` cone triangles `{apex, p i, p (cycNext i)}` over an injective `n`-cycle `p` (`n ≥ 3`)
avoiding `apex` are pairwise distinct, so their image has cardinality `n`. -/
theorem ofTriangles_coneFin_card {α : Type*} [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) (apex : α)
    (p : Fin n → α) (hp_inj : Function.Injective p) (hp_na : ∀ i, p i ≠ apex) :
    (Finset.univ.image (fun i : Fin n ↦
      ({apex, p i, p (PreAbstractSimplicialComplex.cycNext (by omega) i)} : Finset α))).card =
      n := by
  have h0 : 0 < n := by omega
  have hinj : Function.Injective (fun i : Fin n ↦
      ({apex, p i, p (PreAbstractSimplicialComplex.cycNext h0 i)} : Finset α)) := fun i j hij ↦ by
    dsimp only at hij
    have hm1 : p i ∈ ({apex, p j, p (PreAbstractSimplicialComplex.cycNext h0 j)} : Finset α) :=
      hij ▸ by simp
    have hm2 : p (PreAbstractSimplicialComplex.cycNext h0 i) ∈
        ({apex, p j, p (PreAbstractSimplicialComplex.cycNext h0 j)} : Finset α) := hij ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hp_na, false_or] at hm1 hm2
    rcases hm1 with h1 | h1
    · exact hp_inj h1
    · exfalso
      have e1 := congrArg Fin.val (hp_inj h1)
      rw [PreAbstractSimplicialComplex.cycNext_val] at e1
      have hi := i.isLt; have hj := j.isLt
      rcases hm2 with h2 | h2
      · have e2 := congrArg Fin.val (hp_inj h2)
        rw [PreAbstractSimplicialComplex.cycNext_val] at e2
        by_cases hj1 : j.val + 1 < n <;> by_cases hi1 : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hj1] at e1; rw [Nat.mod_eq_of_lt hi1] at e2; omega
        · rw [Nat.mod_eq_of_lt hj1] at e1
          rw [show i.val + 1 = n by omega, Nat.mod_self] at e2; omega
        · rw [show j.val + 1 = n by omega, Nat.mod_self] at e1
          rw [Nat.mod_eq_of_lt hi1] at e2; omega
        · rw [show j.val + 1 = n by omega, Nat.mod_self] at e1
          rw [show i.val + 1 = n by omega, Nat.mod_self] at e2; omega
      · have e2 := congrArg Fin.val (hp_inj h2)
        rw [PreAbstractSimplicialComplex.cycNext_val,
          PreAbstractSimplicialComplex.cycNext_val] at e2
        by_cases hi1 : i.val + 1 < n <;> by_cases hj1 : j.val + 1 < n
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at e2
          rw [Nat.mod_eq_of_lt hj1] at e1; omega
        · rw [Nat.mod_eq_of_lt hi1, show j.val + 1 = n by omega, Nat.mod_self] at e2; omega
        · rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at e2; omega
        · rw [show j.val + 1 = n by omega, Nat.mod_self] at e1; omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A cone triangle over an injective `n`-cycle `p` (`n ≥ 3`) avoiding `apex` contains `p k` if
and only if it is one of the two cone triangles incident to `p k`. -/
theorem ofTriangles_mem_coneFin_iff {α : Type*} [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) (apex : α)
    (p : Fin n → α) (hp_inj : Function.Injective p) (hp_na : ∀ i, p i ≠ apex) (k : Fin n)
    (σ : Finset α) :
    (σ ∈ Finset.univ.image (fun i : Fin n ↦
        ({apex, p i, p (PreAbstractSimplicialComplex.cycNext (by omega) i)} : Finset α)) ∧
      p k ∈ σ) ↔
    σ = {apex, p k, p (PreAbstractSimplicialComplex.cycPrev (by omega) k)} ∨
    σ = {apex, p k, p (PreAbstractSimplicialComplex.cycNext (by omega) k)} := by
  have h0 : 0 < n := by omega
  constructor
  · rintro ⟨hσ, hk⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hσ
    simp only [Finset.mem_insert, Finset.mem_singleton, hp_na, false_or] at hk
    rcases hk with h | h
    · exact Or.inr (by rw [hp_inj h])
    · have hik : i = PreAbstractSimplicialComplex.cycPrev h0 k := by
        rw [hp_inj h, PreAbstractSimplicialComplex.cycPrev_cycNext]
      left; rw [hik, PreAbstractSimplicialComplex.cycNext_cycPrev, Finset.pair_comm (p k)]
  · rintro (rfl | rfl)
    · refine ⟨Finset.mem_image.mpr ⟨PreAbstractSimplicialComplex.cycPrev h0 k, Finset.mem_univ _,
        ?_⟩, by simp⟩
      rw [PreAbstractSimplicialComplex.cycNext_cycPrev, Finset.pair_comm (p k)]
    · exact ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, by simp⟩

/-- Replacing the single cap triangle `{w, y₀, z₀}` of a wheel around `w` by the two cone triangles
`{apex, w, y₀}` and `{apex, w, z₀}` yields a link cycle around `w`. -/
theorem ofTriangles_vertexLink_isLinkCycle_of_cone_cap {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (hcover : ∀ v : α, ∃ s ∈ F, v ∈ s) (h3 : ∀ s ∈ F, s.card = 3)
    {w y₀ z₀ apex : α} {r : ℕ} (hr : 3 ≤ r) (φ : Fin r → α)
    (hφ_inj : Function.Injective φ) (hφ_ne : ∀ i, φ i ≠ w) (hφ_na : ∀ i, φ i ≠ apex)
    (hw_na : w ≠ apex)
    (hends : ({φ ⟨0, by omega⟩, φ ⟨r - 1, by omega⟩} : Finset α) = {y₀, z₀})
    {P : Finset α → Prop} (hP_ncap : ¬ P {w, y₀, z₀})
    (hwheel : ∀ σ : Finset α, (P σ ∨ σ = {w, y₀, z₀}) ↔
      ∃ i : Fin r, σ = {w, φ i, φ (PreAbstractSimplicialComplex.cycNext (by omega) i)})
    (hFw : ∀ σ : Finset α, (σ ∈ F ∧ w ∈ σ) ↔
      P σ ∨ σ = {apex, w, y₀} ∨ σ = {apex, w, z₀}) :
    ((ofTriangles F hcover).vertexLink w).IsLinkCycle := by
  have hr0 : 0 < r := by omega
  have hr10 : 0 < r + 1 := by omega
  have h0last_ne : φ ⟨0, hr0⟩ ≠ φ ⟨r - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hφ_inj h); simp at this; omega
  have hends_cases : (φ ⟨0, hr0⟩ = y₀ ∧ φ ⟨r - 1, by omega⟩ = z₀) ∨
      (φ ⟨0, hr0⟩ = z₀ ∧ φ ⟨r - 1, by omega⟩ = y₀) := by
    have h0 : φ ⟨0, hr0⟩ ∈ ({y₀, z₀} : Finset α) := hends ▸ by simp
    have hl : φ ⟨r - 1, by omega⟩ ∈ ({y₀, z₀} : Finset α) := hends ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 hl
    rcases h0 with h0 | h0 <;> rcases hl with hl | hl
    · exact absurd (h0.trans hl.symm) h0last_ne
    · exact Or.inl ⟨h0, hl⟩
    · exact Or.inr ⟨h0, hl⟩
    · exact absurd (h0.trans hl.symm) h0last_ne
  have hcap_eq : ({w, φ ⟨r - 1, by omega⟩, φ ⟨0, hr0⟩} : Finset α) = {w, y₀, z₀} := by
    rcases hends_cases with ⟨h0, hl⟩ | ⟨h0, hl⟩
    · rw [h0, hl, Finset.pair_comm z₀ y₀]
    · rw [h0, hl]
  have hcones_eq : ∀ σ : Finset α,
      (σ = {apex, w, y₀} ∨ σ = {apex, w, z₀}) ↔
      (σ = {w, φ ⟨r - 1, by omega⟩, apex} ∨ σ = {w, apex, φ ⟨0, hr0⟩}) := fun σ ↦ by
    have h1 : ∀ u : α, ({w, u, apex} : Finset α) = {apex, w, u} := fun u ↦ by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have h2 : ∀ u : α, ({w, apex, u} : Finset α) = {apex, w, u} := fun u ↦ by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h1, h2]
    rcases hends_cases with ⟨h0, hl⟩ | ⟨h0, hl⟩
    · rw [h0, hl, or_comm]
    · rw [h0, hl]
  let ψ : Fin (r + 1) → α := fun j ↦ if h : j.val < r then φ ⟨j.val, h⟩ else apex
  have hψ_lt : ∀ (j : Fin (r + 1)) (h : j.val < r), ψ j = φ ⟨j.val, h⟩ := fun j h ↦ by simp [ψ, h]
  have hψ_ge : ∀ (j : Fin (r + 1)), ¬ j.val < r → ψ j = apex := fun j h ↦ by simp [ψ, h]
  have hψ_inj : Function.Injective ψ := fun i j hij ↦ by
    simp only [ψ] at hij; split_ifs at hij with hi hj
    · exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (hφ_inj hij))
    · exact absurd hij (hφ_na _)
    · exact absurd hij.symm (hφ_na _)
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have hψ_ne : ∀ j, ψ j ≠ w := fun j ↦ by
    simp only [ψ]; split_ifs
    · exact hφ_ne _
    · exact hw_na.symm
  refine ofTriangles_vertexLink_isLinkCycle_of_wheel hcover h3 (by omega : 3 ≤ r + 1)
    ψ hψ_inj hψ_ne fun σ ↦ ?_
  rw [hFw, hcones_eq]
  have hnr1 : PreAbstractSimplicialComplex.cycNext hr10 ⟨r - 1, by omega⟩ = ⟨r, by omega⟩ :=
    Fin.ext (by rw [PreAbstractSimplicialComplex.cycNext_val]; dsimp only
                rw [show r - 1 + 1 = r by omega]; exact Nat.mod_eq_of_lt (by omega))
  have hnr0 : PreAbstractSimplicialComplex.cycNext hr10 ⟨r, by omega⟩ = ⟨0, hr10⟩ :=
    Fin.ext (by rw [PreAbstractSimplicialComplex.cycNext_val]; simp)
  constructor
  · rintro (hP | rfl | rfl)
    · obtain ⟨i, rfl⟩ := (hwheel σ).mp (Or.inl hP)
      have hi_lt : i.val < r - 1 := by
        by_contra hge
        have hil : i = ⟨r - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        rw [hil] at hP
        have hn : PreAbstractSimplicialComplex.cycNext hr0 ⟨r - 1, by omega⟩ = ⟨0, hr0⟩ :=
          Fin.ext (by rw [PreAbstractSimplicialComplex.cycNext_val]
                      simp only [show r - 1 + 1 = r by omega, Nat.mod_self])
        rw [hn, hcap_eq] at hP; exact hP_ncap hP
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      have hni : PreAbstractSimplicialComplex.cycNext hr0 i = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by rw [PreAbstractSimplicialComplex.cycNext_val]
                    exact Nat.mod_eq_of_lt (by omega))
      have hnj : PreAbstractSimplicialComplex.cycNext hr10 ⟨i.val, by omega⟩ =
          ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by rw [PreAbstractSimplicialComplex.cycNext_val]
                    exact Nat.mod_eq_of_lt (by dsimp only; omega))
      rw [hni, hnj, hψ_lt ⟨i.val, by omega⟩ (by dsimp only; omega),
        hψ_lt ⟨i.val + 1, by omega⟩ (by dsimp only; omega)]
    · exact ⟨⟨r - 1, by omega⟩, by
        rw [hnr1, hψ_lt ⟨r - 1, by omega⟩ (by dsimp only; omega),
          hψ_ge ⟨r, by omega⟩ (by dsimp only; omega)]⟩
    · exact ⟨⟨r, by omega⟩, by
        rw [hnr0, hψ_ge ⟨r, by omega⟩ (by dsimp only; omega),
          hψ_lt ⟨0, hr10⟩ (by dsimp only; omega)]⟩
  · rintro ⟨j, rfl⟩
    by_cases hj1 : j.val < r - 1
    · left
      let i : Fin r := ⟨j.val, by omega⟩
      have hni : PreAbstractSimplicialComplex.cycNext hr0 i = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by rw [PreAbstractSimplicialComplex.cycNext_val]; dsimp only [i]
                    exact Nat.mod_eq_of_lt (by omega))
      have hnj : PreAbstractSimplicialComplex.cycNext hr10 j = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by rw [PreAbstractSimplicialComplex.cycNext_val]
                    exact Nat.mod_eq_of_lt (by omega))
      have hstep : ({w, ψ j, ψ (PreAbstractSimplicialComplex.cycNext hr10 j)} : Finset α) =
          {w, φ i, φ (PreAbstractSimplicialComplex.cycNext hr0 i)} := by
        rw [hni, hnj, hψ_lt j (by omega), hψ_lt ⟨j.val + 1, by omega⟩ (by dsimp only; omega)]
      rw [hstep]
      rcases (hwheel _).mpr ⟨i, rfl⟩ with hP | hcap
      · exact hP
      · exfalso; rw [← hcap_eq] at hcap
        have hm1 : φ i ∈ ({w, φ ⟨r - 1, by omega⟩, φ ⟨0, hr0⟩} : Finset α) := hcap ▸ by simp
        have hm2 : φ (PreAbstractSimplicialComplex.cycNext hr0 i) ∈
            ({w, φ ⟨r - 1, by omega⟩, φ ⟨0, hr0⟩} : Finset α) := hcap ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hφ_ne, false_or] at hm1 hm2
        have hi0 : j.val = 0 := by
          rcases hm1 with h | h
          · have := congrArg Fin.val (hφ_inj h); dsimp only [i] at this; omega
          · have := congrArg Fin.val (hφ_inj h); dsimp only [i] at this; exact this
        rw [hni] at hm2
        rcases hm2 with h | h <;> (have := congrArg Fin.val (hφ_inj h); dsimp only at this; omega)
    · by_cases hj2 : j.val = r - 1
      · right; left
        have hj' : j = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; exact hj2)
        rw [hj', hnr1, hψ_lt ⟨r - 1, by omega⟩ (by dsimp only; omega),
          hψ_ge ⟨r, by omega⟩ (by dsimp only; omega)]
      · right; right
        have hj' : j = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
        rw [hj', hnr0, hψ_ge ⟨r, by omega⟩ (by dsimp only; omega),
          hψ_lt ⟨0, hr10⟩ (by dsimp only; omega)]

end OfTrianglesHelpers
end AbstractSimplicialComplex
