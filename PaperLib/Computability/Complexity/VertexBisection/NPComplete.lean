module

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.VertexBisection.Defs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Choose.Basic

/-!
# $\mathrm{NP}$-Completeness of Vertex Bisection via Independent Set

Constructs Karp's polynomial-time many-one reduction
`Computability.independentSetToVertexBisection` from `Computability.independentSetLanguage` to
`Computability.vertexBisectionLanguage`, proves exact soundness and completeness
(`Computability.independentSetToVertexBisection_mem_iff`), establishes polynomial-time
computability (`Computability.computableInPolyTime_independentSetToVertexBisection`), and deduces
unconditional $\mathrm{NP}$-completeness (`Computability.vertexBisectionLanguage_isNPComplete`)
and the $\mathrm{P} = \mathrm{NP}$ collapse criterion
(`Computability.inP_vertexBisectionLanguage_iff_eq`) under standard Lean axioms.

## Main declarations

- `Computability.independentSetToVertexBisection`
- `Computability.independentSetToVertexBisection_mem_iff`
- `Computability.computableInPolyTime_independentSetToVertexBisection`
- `Computability.polyTimeManyOneReducible_independentSet_vertexBisection`
- `Computability.vertexBisectionLanguage_isNPHard`
- `Computability.vertexBisectionLanguage_isNPComplete`
- `Computability.inP_vertexBisectionLanguage_iff_eq`

## References

* Walid Ben-Ameur, Harmender Gahlawat, Alessandro Maddaloni, *Hunting a rabbit: complexity,
  approximability and some characterizations*, arXiv:2502.15982 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma encodeFinGraph_getD_linear (G : SimpleGraph.FinGraph) {p : ℕ} (hp : p < G.1 * G.1) :
    (SimpleGraph.encodeFinGraph G).getD p false =
      let _ := Classical.decRel G.2.Adj
      let hpos : 0 < G.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
      decide (G.2.Adj ⟨p / G.1, Nat.div_lt_of_lt_mul hp⟩ ⟨p % G.1, Nat.mod_lt p hpos⟩) := by
  have hpos : 0 < G.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
  have hdiv : p / G.1 * G.1 + p % G.1 = p := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod p G.1
  have h := encodeFinGraph_getD_entry G ⟨p / G.1, Nat.div_lt_of_lt_mul hp⟩
    ⟨p % G.1, Nat.mod_lt p hpos⟩
  simpa [hdiv] using h

private noncomputable def vbIsEdge {n : ℕ} (G₀ : SimpleGraph (Fin n)) (p : ℕ) : Bool :=
  let _ := Classical.decRel G₀.Adj
  if hp : p < n * n then
    decide (p / n < p % n) &&
      !decide (G₀.Adj ⟨p / n, Nat.div_lt_of_lt_mul hp⟩
        ⟨p % n, Nat.mod_lt p (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp)⟩)
  else false

private noncomputable def vbEdges {n : ℕ} (G₀ : SimpleGraph (Fin n)) : List ℕ :=
  (List.range (n * n)).filter (vbIsEdge G₀)

private noncomputable def vbRank {n : ℕ} (G₀ : SimpleGraph (Fin n)) (p : ℕ) : ℕ :=
  ((List.range p).filter (vbIsEdge G₀)).length

private noncomputable def vbIsEndpt {n : ℕ} (G₀ : SimpleGraph (Fin n)) (k w : ℕ) : Bool :=
  (List.range (n * n)).any fun p ↦
    vbIsEdge G₀ p && decide (vbRank G₀ p = k) && (decide (w = p / n) || decide (w = p % n))

private noncomputable def vbAdjBool {n : ℕ} (G₀ : SimpleGraph (Fin n)) (r u v : ℕ) : Bool :=
  let m := (vbEdges G₀).length
  let T := n + m + 2
  let kA := T - r.choose 2
  let kB := T - (n - r)
  let inKA (x : ℕ) : Bool := decide (x < kA)
  let inKB (x : ℕ) : Bool := decide (kA ≤ x) && decide (x < kA + kB)
  let inV (x : ℕ) : Bool := decide (kA + kB ≤ x) && decide (x < kA + kB + n)
  let inX (x : ℕ) : Bool := decide (kA + kB + n ≤ x)
  (inKA u && inKA v) || (inKB u && inKB v) ||
  (inKA u && inX v) || (inX u && inKA v) ||
  (inKB u && inV v) || (inV u && inKB v) ||
  (inV u && inX v && vbIsEndpt G₀ (v - (kA + kB + n)) (u - (kA + kB))) ||
  (inX u && inV v && vbIsEndpt G₀ (u - (kA + kB + n)) (v - (kA + kB)))

private lemma vbAdjBool_symm {n : ℕ} (G₀ : SimpleGraph (Fin n)) (r u v : ℕ)
    (h : vbAdjBool G₀ r u v = true) : vbAdjBool G₀ r v u = true := by
  simp only [vbAdjBool, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · left; left; left; left; left; left; left; exact ⟨h.2, h.1⟩
  · left; left; left; left; left; left; right; exact ⟨h.2, h.1⟩
  · left; left; left; left; right; exact ⟨h.2, h.1⟩
  · left; left; left; left; left; right; exact ⟨h.2, h.1⟩
  · left; left; right; exact ⟨h.2, h.1⟩
  · left; left; left; right; exact ⟨h.2, h.1⟩
  · right; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  · left; right; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩

private noncomputable def vbMain (I : IndependentSetInstance) : VertexBisectionInstance :=
  let n := I.1.1
  let r := I.2
  let m := (vbEdges I.1.2).length
  let cMax := r + m - r.choose 2
  let T := n + m + 2
  let kA := T - r.choose 2
  let kB := T - (n - r)
  let N := kA + kB + n + m
  (⟨N,
    { Adj := fun u v ↦ u ≠ v ∧ vbAdjBool I.1.2 r u.val v.val = true
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, vbAdjBool_symm I.1.2 r _ _ h⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, cMax)

/-- Polynomial-time Karp reduction from `independentSetLanguage` to `vertexBisectionLanguage`.
Trivial boundary regimes (`r = 0`, `r = 1`, `r > n`, or fewer than `r.choose 2` complement edges)
route to `yesWitnessVertexBisection` or `noWitnessVertexBisection`. For `2 ≤ r ≤ n` with
`r.choose 2 ≤ m` complement edges `{u, v}` (`u < v`), builds a 4-block graph on `N = 2T + cMax`
vertices (`T = n + m + 2`, `cMax = r + m - r.choose 2`) with cliques `K_A` (`T - r.choose 2`) and
`K_B` (`T - (n - r)`), independent sets `V` (`n`) and `X` (`m`), complete `K_A–X` and `K_B–V`
joins, and edge-incidence `X–V` edges, with target `cMax`. -/
noncomputable def independentSetToVertexBisection (I : IndependentSetInstance) :
    VertexBisectionInstance :=
  let n := I.1.1
  let r := I.2
  if r = 0 then yesWitnessVertexBisection
  else if r = 1 then if 1 ≤ n then yesWitnessVertexBisection else noWitnessVertexBisection
  else if n < r then noWitnessVertexBisection
  else if (vbEdges I.1.2).length < r.choose 2 then noWitnessVertexBisection
  else vbMain I

private lemma filter_range_rank_bij (N : ℕ) (P : ℕ → Bool) :
    (∀ p < N, P p = true →
      ∃ h : ((List.range p).filter P).length < ((List.range N).filter P).length,
        ((List.range N).filter P)[((List.range p).filter P).length]'h = p) ∧
    (∀ k (hk : k < ((List.range N).filter P).length),
      ((List.range N).filter P)[k]'hk < N ∧
      P (((List.range N).filter P)[k]'hk) = true ∧
      ((List.range (((List.range N).filter P)[k]'hk)).filter P).length = k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases ih with ⟨ih1, ih2⟩
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    cases hPN : P N
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine ⟨fun p hp hPp ↦ ih1 p (by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
        · exact hlt
        · rw [hPN] at hPp; cases hPp) hPp, fun k hk ↦ ?_⟩
      obtain ⟨hlt, hP, hr⟩ := ih2 k hk
      exact ⟨hlt.trans (Nat.lt_succ_self N), hP, hr⟩
    · simp only [↓reduceIte]
      set L := (List.range N).filter P
      have hLlen : (L ++ [N]).length = L.length + 1 := by simp
      refine ⟨fun p hp hPp ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpN | rfl
        · obtain ⟨h, heq⟩ := ih1 p hpN hPp
          refine ⟨by rw [hLlen]; exact Nat.lt_succ_of_lt h, ?_⟩
          rw [List.getElem_append_left h]
          exact heq
        · refine ⟨by rw [hLlen]; dsimp [L]; omega, ?_⟩
          rw [List.getElem_append_right le_rfl]
          simp
      · rw [hLlen] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | hkN
        · rw [List.getElem_append_left hkN]
          obtain ⟨hlt, hP, hr⟩ := ih2 k hkN
          exact ⟨hlt.trans (Nat.lt_succ_self N), hP, hr⟩
        · have heq : (L ++ [N])[k]'(by rw [hLlen]; exact hk) = N := by
            rw [List.getElem_append_right (by omega)]
            simp [hkN]
          rw [heq]
          exact ⟨Nat.lt_succ_self N, hPN, by simp [L, hkN]⟩

private lemma card_ltPairs_eq_choose {n : ℕ} (R : Finset (Fin n)) :
    ((R ×ˢ R).filter (fun p ↦ p.1 < p.2)).card = R.card.choose 2 := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
    have hsplit : ((insert a R ×ˢ insert a R).filter (fun p ↦ p.1 < p.2)) =
        ((R ×ˢ R).filter (fun p ↦ p.1 < p.2)) ∪
          ((R.filter (fun b ↦ a < b)).image (fun b ↦ (a, b)) ∪
           (R.filter (fun b ↦ b < a)).image (fun b ↦ (b, a))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨rfl | hu, rfl | hv⟩, huv⟩
        · exact (lt_irrefl _ huv).elim
        · right; left; exact ⟨v, ⟨hv, huv⟩, rfl⟩
        · right; right; exact ⟨u, ⟨hu, huv⟩, rfl⟩
        · left; exact ⟨⟨hu, hv⟩, huv⟩
      · rintro (⟨⟨hu, hv⟩, huv⟩ | (⟨b, ⟨hb, hab⟩, h⟩ | ⟨b, ⟨hb, hba⟩, h⟩))
        · exact ⟨⟨Or.inr hu, Or.inr hv⟩, huv⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hab⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨⟨Or.inr hb, Or.inl rfl⟩, hba⟩
    have hd1 : Disjoint ((R ×ˢ R).filter (fun p ↦ p.1 < p.2))
        ((R.filter (fun b ↦ a < b)).image (fun b ↦ (a, b)) ∪
         (R.filter (fun b ↦ b < a)).image (fun b ↦ (b, a))) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image] at huv ⊢
      rintro (⟨b, _, h⟩ | ⟨b, _, h⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ha huv.1.1
      · exact ha huv.1.2
    have hd2 : Disjoint ((R.filter (fun b ↦ a < b)).image (fun b ↦ (a, b)))
        ((R.filter (fun b ↦ b < a)).image (fun b ↦ (b, a))) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro ⟨b₁, ⟨hb₁, hlt₁⟩, h₁⟩ ⟨b₂, ⟨hb₂, hlt₂⟩, h₂⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨h2a, h2b⟩ := Prod.mk.inj h₂
      omega
    have hpart : (R.filter (fun b ↦ a < b)).card + (R.filter (fun b ↦ b < a)).card = R.card := by
      have hunion : R.filter (fun b ↦ a < b) ∪ R.filter (fun b ↦ b < a) = R := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter]
        refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hb ↦ ?_⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · left; exact ⟨hb, hlt⟩
        · exact (ha hb).elim
        · right; exact ⟨hb, hgt⟩
      have hd3 : Disjoint (R.filter (fun b ↦ a < b)) (R.filter (fun b ↦ b < a)) := by
        rw [Finset.disjoint_left]
        intro b h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact lt_asymm h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hd3, hunion]
    have hinj1 : Function.Injective (fun b : Fin n ↦ (a, b)) := fun _ _ h ↦ (Prod.mk.inj h).2
    have hinj2 : Function.Injective (fun b : Fin n ↦ (b, a)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hsplit, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      ih, hpart, Finset.card_insert_of_notMem ha, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

private lemma choose_two_lt_of_lt {w r : ℕ} (hr : 2 ≤ r) (hw : w < r) :
    w.choose 2 < r.choose 2 := by
  have hk : 1 ≤ r - 1 := by omega
  have h1 : w ≤ r - 1 := by omega
  have h2 : w.choose 2 ≤ (r - 1).choose 2 := Nat.choose_le_choose 2 h1
  have hr_eq : r = (r - 1) + 1 := by omega
  have h3 : r.choose 2 = (r - 1).choose 2 + (r - 1) := by
    conv_lhs => rw [hr_eq]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

/-- Exact soundness and completeness of `independentSetToVertexBisection`. -/
theorem independentSetToVertexBisection_mem_iff (I : IndependentSetInstance) :
    independentSetToVertexBisection I ∈ vertexBisectionLanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, G₀⟩, r⟩
  dsimp only [independentSetToVertexBisection]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte]
    exact ⟨fun _ ↦ zero_mem_independentSetLanguage ⟨n, G₀⟩,
      fun _ ↦ yesWitnessVertexBisection_mem⟩
  simp only [hr0, ↓reduceIte]
  by_cases hr1 : r = 1
  · subst hr1
    simp only [↓reduceIte]
    by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte, yesWitnessVertexBisection_mem, true_iff,
        mem_independentSetLanguage_iff]
      exact ⟨{⟨0, hn1⟩}, by simp [SimpleGraph.isNIndepSet_iff]⟩
    · simp only [hn1, ↓reduceIte, noWitnessVertexBisection_not_mem, false_iff,
        mem_independentSetLanguage_iff]
      rintro ⟨s, hs⟩
      have hcard : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
      have := hs.card_eq
      omega
  simp only [hr1, ↓reduceIte]
  by_cases hnr : n < r
  · simp only [hnr, ↓reduceIte, noWitnessVertexBisection_not_mem, false_iff,
      mem_independentSetLanguage_iff]
    rintro ⟨s, hs⟩
    have hcard : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
    have := hs.card_eq
    omega
  simp only [hnr, ↓reduceIte]
  have hr2 : 2 ≤ r := by omega
  have hrn : r ≤ n := by omega
  have hn_pos : 0 < n := by omega
  let edges := vbEdges G₀
  let m := edges.length
  have hbij := filter_range_rank_bij (n * n) (vbIsEdge G₀)
  have hisEndpt_iff : ∀ {k w : ℕ} (hk : k < m),
      vbIsEndpt G₀ k w = true ↔ w = edges[k] / n ∨ w = edges[k] % n := by
    intro k w hk
    simp only [vbIsEndpt, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, ⟨hEp, hrk⟩, hw⟩
      obtain ⟨h_lt, heq⟩ := hbij.1 p hp hEp
      have heq_idx : (⟨vbRank G₀ p, h_lt⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hrk
      have heqk : edges[k] = p := by
        have h' := congrArg (fun idx : Fin m ↦ edges[idx.val]'idx.isLt) heq_idx
        exact h'.symm.trans heq
      rwa [heqk]
    · intro hw
      obtain ⟨hlt, hEp, hrk⟩ := hbij.2 k hk
      exact ⟨edges[k], hlt, ⟨hEp, hrk⟩, hw⟩
  have hEdge_iff : ∀ {p : ℕ} (hp : p < n * n),
      (vbIsEdge G₀ p = true ↔ p / n < p % n ∧
        ¬ G₀.Adj ⟨p / n, Nat.div_lt_of_lt_mul hp⟩ ⟨p % n, Nat.mod_lt p hn_pos⟩) := by
    intro p hp
    simp [vbIsEdge, hp]
  have hIndep_pairs : ∀ (R : Finset (Fin n)), G₀.IsNIndepSet r R →
      let S := (R ×ˢ R).filter (fun q ↦ q.1 < q.2)
      (∀ q ∈ S, vbRank G₀ (q.1.val * n + q.2.val) < m) ∧
      (∀ q ∈ S, (h : vbRank G₀ (q.1.val * n + q.2.val) < m) →
        edges[vbRank G₀ (q.1.val * n + q.2.val)]'h = q.1.val * n + q.2.val) ∧
      Set.InjOn (fun q : Fin n × Fin n ↦ vbRank G₀ (q.1.val * n + q.2.val)) S := by
    intro R hR S
    have hS_lt : ∀ q ∈ S, q.1.val * n + q.2.val < n * n :=
        fun q _ ↦ by nlinarith [q.1.isLt, q.2.isLt]
    have hS_edge : ∀ q ∈ S, vbIsEdge G₀ (q.1.val * n + q.2.val) = true := fun q hq ↦ by
      have hqlt : q.1.val * n + q.2.val < n * n := hS_lt q hq
      simp only [S, Finset.mem_filter, Finset.mem_product] at hq
      rw [hEdge_iff hqlt]
      have hdiv : (q.1.val * n + q.2.val) / n = q.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt q.2.isLt, add_zero]
      have hmod : (q.1.val * n + q.2.val) % n = q.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
      refine ⟨by rw [hdiv, hmod]; exact hq.2, ?_⟩
      have hfin1 : (⟨(q.1.val * n + q.2.val) / n, Nat.div_lt_of_lt_mul hqlt⟩ : Fin n) = q.1 :=
        Fin.ext hdiv
      have hfin2 : (⟨(q.1.val * n + q.2.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = q.2 :=
        Fin.ext hmod
      rw [hfin1, hfin2]
      exact hR.isIndepSet hq.1.1 hq.1.2 (ne_of_lt hq.2)
    refine ⟨fun q hq ↦ (hbij.1 _ (hS_lt q hq) (hS_edge q hq)).1,
      fun q hq _ ↦ (hbij.1 _ (hS_lt q hq) (hS_edge q hq)).2, fun q₁ hq₁ q₂ hq₂ heq ↦ ?_⟩
    obtain ⟨h1, he1⟩ := hbij.1 (q₁.1.val * n + q₁.2.val) (hS_lt q₁ hq₁) (hS_edge q₁ hq₁)
    obtain ⟨h2, he2⟩ := hbij.1 (q₂.1.val * n + q₂.2.val) (hS_lt q₂ hq₂) (hS_edge q₂ hq₂)
    have hget : (vbEdges G₀)[vbRank G₀ (q₁.1.val * n + q₁.2.val)]'h1 =
        (vbEdges G₀)[vbRank G₀ (q₂.1.val * n + q₂.2.val)]'h2 := by congr 1
    have hp_eq : q₁.1.val * n + q₁.2.val = q₂.1.val * n + q₂.2.val := by
      rw [← he1, ← he2]; exact hget
    have hdiv1 : (q₁.1.val * n + q₁.2.val) / n = q₁.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt q₁.2.isLt, add_zero]
    have hmod1 : (q₁.1.val * n + q₁.2.val) % n = q₁.2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q₁.2.isLt]
    have hdiv2 : (q₂.1.val * n + q₂.2.val) / n = q₂.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt q₂.2.isLt, add_zero]
    have hmod2 : (q₂.1.val * n + q₂.2.val) % n = q₂.2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q₂.2.isLt]
    ext <;> [rw [← hdiv1, ← hdiv2, hp_eq]; rw [← hmod1, ← hmod2, hp_eq]]
  by_cases hmr : m < r.choose 2
  · have hmr' : (vbEdges G₀).length < r.choose 2 := hmr
    simp only [hmr', ↓reduceIte]
    simp only [noWitnessVertexBisection_not_mem, false_iff, mem_independentSetLanguage_iff]
    rintro ⟨R, hR⟩
    obtain ⟨hS_map, _, hS_inj⟩ := hIndep_pairs R hR
    have hcard_le := Finset.card_le_card_of_injOn
      (fun q : Fin n × Fin n ↦ vbRank G₀ (q.1.val * n + q.2.val))
      (fun q hq ↦ Finset.mem_range.mpr (hS_map q hq)) hS_inj
    rw [Finset.card_range, card_ltPairs_eq_choose R, hR.card_eq] at hcard_le
    omega
  have hmr' : ¬ (vbEdges G₀).length < r.choose 2 := hmr
  simp only [hmr', ↓reduceIte]
  have hrm : r.choose 2 ≤ m := by omega
  let cMax := r + m - r.choose 2
  let T := n + m + 2
  let kA := T - r.choose 2
  let kB := T - (n - r)
  let N := kA + kB + n + m
  have hN_eq : N = 2 * T + cMax := by
    dsimp only [N, kA, kB, T, cMax]
    omega
  have hcMax_lt_kA : cMax + 1 < kA := by
    dsimp only [cMax, kA, T]; omega
  have hr2_pos : 1 ≤ r.choose 2 := by
    rw [Nat.choose_two_right]
    have hr1' : 1 ≤ r - 1 := by omega
    have : 2 ≤ r * (r - 1) := by nlinarith
    omega
  have hcMax_lt_kB : cMax + 1 < kB := by
    dsimp only [cMax, kB, T]; omega
  have hn_lt_T : n < T := by
    dsimp only [T]; omega
  let H : SimpleGraph (Fin N) := (vbMain (⟨n, G₀⟩, r)).1.2
  change vbMain (⟨n, G₀⟩, r) ∈ vertexBisectionLanguage ↔
    (⟨n, G₀⟩, r) ∈ independentSetLanguage
  rw [mem_vertexBisectionLanguage_iff_exists, mem_independentSetLanguage_iff]
  change (∃ A B C : Set (Fin N),
    H.IsBalancedVertexSeparator A B C ∧ C.ncard ≤ cMax) ↔ ∃ R, G₀.IsNIndepSet r R
  have hkA_val : kA = n + (vbEdges G₀).length + 2 - r.choose 2 := rfl
  have hkB_val : kB = n + (vbEdges G₀).length + 2 - (n - r) := rfl
  constructor
  · rintro ⟨A, B, C, hsep, hC⟩
    have hsum := hsep.ncard_sum_eq
    rw [Nat.card_fin] at hsum
    have hsum' : A.ncard + B.ncard + C.ncard = 2 * T + cMax := hsum.trans hN_eq
    obtain ⟨hAB, hAC, hBC, huniv, hbal1, hbal2, hnoedge⟩ :=
      SimpleGraph.isBalancedVertexSeparator_iff.mp hsep
    have hTA : T ≤ A.ncard := by omega
    have hTB : T ≤ B.ncard := by omega
    let KA : Set (Fin N) := {x | x.val < kA}
    let KB : Set (Fin N) := {x | kA ≤ x.val ∧ x.val < kA + kB}
    let Vset : Set (Fin N) := {x | kA + kB ≤ x.val ∧ x.val < kA + kB + n}
    let Xset : Set (Fin N) := {x | kA + kB + n ≤ x.val}
    have hKA_card : KA.ncard = kA := by
      let fKA : Fin kA → Fin N := fun i ↦ ⟨i.val, by omega⟩
      have hfKA : Function.Injective fKA := fun i j h ↦
        Fin.ext (by simpa [fKA] using congrArg Fin.val h)
      have hrg : Set.range fKA = KA := by
        ext x
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact i.isLt, fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
      rw [← hrg, Set.ncard_range_of_injective hfKA, Nat.card_fin]
    have hKB_card : KB.ncard = kB := by
      let fKB : Fin kB → Fin N := fun i ↦ ⟨kA + i.val, by omega⟩
      have hfKB : Function.Injective fKB := fun i j h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [fKB] at this; omega)
      have hrg : Set.range fKB = KB := by
        ext x
        have hxN : x.val < kA + kB + n + m := x.isLt
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
        · have := congrArg Fin.val hi; dsimp [fKB] at this; exact ⟨by omega, by omega⟩
        · change kA ≤ x.val ∧ x.val < kA + kB at hx
          exact ⟨⟨x.val - kA, by omega⟩, Fin.ext (by dsimp [fKB]; omega)⟩
      rw [← hrg, Set.ncard_range_of_injective hfKB, Nat.card_fin]
    have hV_card : Vset.ncard = n := by
      let fV : Fin n → Fin N := fun i ↦ ⟨kA + kB + i.val, by omega⟩
      have hfV : Function.Injective fV := fun i j h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [fV] at this; omega)
      have hrg : Set.range fV = Vset := by
        ext x
        have hxN : x.val < kA + kB + n + m := x.isLt
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
        · have := congrArg Fin.val hi; dsimp [fV] at this; exact ⟨by omega, by omega⟩
        · change kA + kB ≤ x.val ∧ x.val < kA + kB + n at hx
          exact ⟨⟨x.val - (kA + kB), by omega⟩, Fin.ext (by dsimp [fV]; omega)⟩
      rw [← hrg, Set.ncard_range_of_injective hfV, Nat.card_fin]
    have hCKA : C.ncard < KA.ncard := by rw [hKA_card]; omega
    obtain ⟨x₀, hx₀_KA, hx₀_notC⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard hCKA
    have hx₀_AB : x₀ ∈ A ∪ B := by
      have hx₀_univ : x₀ ∈ A ∪ B ∪ C := huniv ▸ Set.mem_univ x₀
      rcases hx₀_univ with h | h
      · exact h
      · exact (hx₀_notC h).elim
    have main_step : ∀ (A' B' : Set (Fin N)),
        H.IsBalancedVertexSeparator A' B' C → T ≤ A'.ncard → T ≤ B'.ncard →
        x₀ ∈ A' → ∃ R : Finset (Fin n), G₀.IsNIndepSet r R := by
      intro A' B' hs' hTA' hTB' hx₀A'
      classical
      obtain ⟨hsAB, _, _, _, _, _, hsnoedge⟩ := SimpleGraph.isBalancedVertexSeparator_iff.mp hs'
      have hKA_B' : Disjoint KA B' := by
        rw [Set.disjoint_left]
        intro x hxKA hxB'
        by_cases hxx₀ : x = x₀
        · subst hxx₀; exact Set.disjoint_left.mp hsAB hx₀A' hxB'
        · have hadj : H.Adj x₀ x := ⟨Ne.symm hxx₀, by
            simp only [vbAdjBool, ← hkA_val, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            left; left; left; left; left; left; left; exact ⟨hx₀_KA, hxKA⟩⟩
          exact hsnoedge hx₀A' hxB' hadj
      have hX_B' : Disjoint Xset B' := by
        rw [Set.disjoint_left]
        intro x hxX hxB'
        have hne : x₀ ≠ x := fun h ↦ by
          have := congrArg Fin.val h
          have : x₀.val < kA := hx₀_KA
          have : kA + kB + n ≤ x.val := hxX
          omega
        have hadj : H.Adj x₀ x := ⟨hne, by
          simp only [vbAdjBool, ← hkA_val, ← hkB_val, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq]
          left; left; left; left; left; right; exact ⟨hx₀_KA, hxX⟩⟩
        exact hsnoedge hx₀A' hxB' hadj
      have hB'_sub : B' ⊆ KB ∪ Vset := by
        intro x hxB'
        by_cases h1 : x.val < kA
        · exact (Set.disjoint_left.mp hKA_B' h1 hxB').elim
        · by_cases h2 : x.val < kA + kB
          · left; exact ⟨by omega, h2⟩
          · by_cases h3 : x.val < kA + kB + n
            · right; exact ⟨by omega, h3⟩
            · exact (Set.disjoint_left.mp hX_B' (by change kA + kB + n ≤ x.val; omega) hxB').elim
      have hKB_B' : (KB ∩ B').Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hdisj_KB : Disjoint KB B' := Set.disjoint_iff_inter_eq_empty.mpr hemp
        have hBV : B' ⊆ Vset := fun x hx ↦
          (hB'_sub hx).elim (fun h ↦ (Set.disjoint_left.mp hdisj_KB h hx).elim) id
        have := Set.ncard_le_ncard hBV
        rw [hV_card] at this
        omega
      obtain ⟨y₀, hy₀_KB, hy₀_B'⟩ := hKB_B'
      have hKB_A' : Disjoint KB A' := by
        rw [Set.disjoint_left]
        intro x hxKB hxA'
        by_cases hxy₀ : x = y₀
        · subst hxy₀; exact Set.disjoint_left.mp hsAB hxA' hy₀_B'
        · have hadj : H.Adj x y₀ := ⟨hxy₀, by
            simp only [vbAdjBool, ← hkA_val, ← hkB_val, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq]
            left; left; left; left; left; left; right
            exact ⟨⟨hxKB.1, hxKB.2⟩, ⟨hy₀_KB.1, hy₀_KB.2⟩⟩⟩
          exact hsnoedge hxA' hy₀_B' hadj
      have hV_A' : Disjoint Vset A' := by
        rw [Set.disjoint_left]
        intro x hxV hxA'
        have hne : x ≠ y₀ := fun h ↦ by
          have := congrArg Fin.val h
          have : kA + kB ≤ x.val := hxV.1
          have : y₀.val < kA + kB := hy₀_KB.2
          omega
        have hadj : H.Adj x y₀ := ⟨hne, by
          simp only [vbAdjBool, ← hkA_val, ← hkB_val, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq]
          left; left; right; exact ⟨⟨hxV.1, hxV.2⟩, ⟨hy₀_KB.1, hy₀_KB.2⟩⟩⟩
        exact hsnoedge hxA' hy₀_B' hadj
      have hA'_sub : A' ⊆ KA ∪ Xset := by
        intro x hxA'
        by_cases h1 : x.val < kA
        · left; exact h1
        · by_cases h2 : x.val < kA + kB
          · exact (Set.disjoint_left.mp hKB_A' ⟨by omega, h2⟩ hxA').elim
          · by_cases h3 : x.val < kA + kB + n
            · exact (Set.disjoint_left.mp hV_A' ⟨by omega, h3⟩ hxA').elim
            · right; change kA + kB + n ≤ x.val; omega
      have hAX_card : r.choose 2 ≤ (A' ∩ Xset).ncard := by
        have hsub : A' ⊆ KA ∪ (A' ∩ Xset) := fun x hx ↦
          (hA'_sub hx).elim Or.inl fun hX ↦ Or.inr ⟨hx, hX⟩
        have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
        rw [hKA_card] at hle
        dsimp only [kA] at hle
        omega
      have hBV_card : n - r ≤ (B' ∩ Vset).ncard := by
        have hsub : B' ⊆ KB ∪ (B' ∩ Vset) := fun x hx ↦
          (hB'_sub hx).elim Or.inl fun hV ↦ Or.inr ⟨hx, hV⟩
        have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
        rw [hKB_card] at hle
        dsimp only [kB] at hle
        omega
      let W : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦
        (⟨kA + kB + w.val, by omega⟩ : Fin N) ∉ B'
      let Bfin : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦
        (⟨kA + kB + w.val, by omega⟩ : Fin N) ∈ B'
      have hBfin_card : (B' ∩ Vset).ncard ≤ Bfin.card := by
        let g : Fin N → Fin n := fun x ↦
          if h : x.val < kA + kB + n then ⟨x.val - (kA + kB), by omega⟩ else ⟨0, hn_pos⟩
        have hg_map : ∀ x ∈ B' ∩ Vset, g x ∈ Bfin := fun x ⟨hxB', hxV⟩ ↦ by
          simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and]
          have hxv1 : kA + kB ≤ x.val := hxV.1
          have hxv2 : x.val < kA + kB + n := hxV.2
          have : (⟨kA + kB + (g x).val, by omega⟩ : Fin N) = x := by
            simp only [g, hxv2, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega)
          rwa [this]
        have hg_inj : Set.InjOn g (B' ∩ Vset) := fun x hx y hy hxy ↦ by
          have := congrArg Fin.val hxy
          have hxv1 : kA + kB ≤ x.val := hx.2.1
          have hxv2 : x.val < kA + kB + n := hx.2.2
          have hyv1 : kA + kB ≤ y.val := hy.2.1
          have hyv2 : y.val < kA + kB + n := hy.2.2
          simp only [g, hxv2, hyv2, ↓reduceDIte] at this
          exact Fin.ext (by omega)
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard_of_injOn g hg_map hg_inj
      have hWB_disj : Disjoint W Bfin := by
        rw [Finset.disjoint_left]
        intro w hwW hwB
        simp only [W, Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hwW hwB
        exact hwW hwB
      have hWB_union : W ∪ Bfin = Finset.univ := by
        ext w
        simp only [W, Bfin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em' _
      have hW_le : W.card ≤ r := by
        have hsumWB : W.card + Bfin.card = n := by
          rw [← Finset.card_union_of_disjoint hWB_disj, hWB_union, Finset.card_univ,
            Fintype.card_fin]
        omega
      let AXfin : Finset (Fin N) := (A' ∩ Xset).toFinset
      have hAXfin_card : r.choose 2 ≤ AXfin.card := by
        rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
      let toPair : Fin N → Fin n × Fin n := fun x ↦
        if hx : x.val - (kA + kB + n) < m then
          let p := edges[x.val - (kA + kB + n)]'hx
          have hp_lt := (hbij.2 _ hx).1
          (⟨p / n, Nat.div_lt_of_lt_mul hp_lt⟩, ⟨p % n, Nat.mod_lt p hn_pos⟩)
        else (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
      have hAX_idx : ∀ x ∈ AXfin, x.val - (kA + kB + n) < m ∧ kA + kB + n ≤ x.val := fun x hx ↦ by
        have hx' := (Set.mem_toFinset.mp hx).2
        have hNlt : x.val < N := x.isLt
        exact ⟨by dsimp [N] at hNlt; omega, hx'⟩
      have htoPair_spec : ∀ x ∈ AXfin,
          let q := toPair x
          q.1 < q.2 ∧ ¬ G₀.Adj q.1 q.2 ∧ q.1 ∈ W ∧ q.2 ∈ W := by
        intro x hx
        obtain ⟨hx_lt, hx_ge⟩ := hAX_idx x hx
        have hxA' : x ∈ A' := (Set.mem_toFinset.mp hx).1
        let k := x.val - (kA + kB + n)
        let p := edges[k]'hx_lt
        obtain ⟨hp_lt, hp_edge, _⟩ := hbij.2 k hx_lt
        have hp_prop := (hEdge_iff hp_lt).mp hp_edge
        have hq_eq : toPair x =
            (⟨p / n, Nat.div_lt_of_lt_mul hp_lt⟩, ⟨p % n, Nat.mod_lt p hn_pos⟩) := by
          simp [toPair, hx_lt, k, p]
        rw [hq_eq]
        refine ⟨hp_prop.1, hp_prop.2, ?_, ?_⟩
        · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          intro huB'
          have hlt_u : p / n < n := Nat.div_lt_of_lt_mul hp_lt
          let xu : Fin N := ⟨kA + kB + p / n, by dsimp [N]; omega⟩
          have hxu_val : xu.val = kA + kB + p / n := rfl
          have hne : x ≠ xu := fun h ↦ by
            have := congrArg Fin.val h; omega
          have hend : vbIsEndpt G₀ k (p / n) = true := (hisEndpt_iff hx_lt).mpr (Or.inl rfl)
          have hadj : H.Adj x xu := ⟨hne, by
            simp only [vbAdjBool, ← hkA_val, ← hkB_val, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq]
            right
            exact ⟨⟨hx_ge, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt_u _⟩⟩,
              by simpa [xu, k] using hend⟩⟩
          exact hsnoedge hxA' huB' hadj
        · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hvB'
          have hlt_v : p % n < n := Nat.mod_lt p hn_pos
          let xv : Fin N := ⟨kA + kB + p % n, by dsimp [N]; omega⟩
          have hxv_val : xv.val = kA + kB + p % n := rfl
          have hne : x ≠ xv := fun h ↦ by
            have := congrArg Fin.val h; omega
          have hend : vbIsEndpt G₀ k (p % n) = true := (hisEndpt_iff hx_lt).mpr (Or.inr rfl)
          have hadj : H.Adj x xv := ⟨hne, by
            simp only [vbAdjBool, ← hkA_val, ← hkB_val, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq]
            right
            exact ⟨⟨hx_ge, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt_v _⟩⟩,
              by simpa [xv, k] using hend⟩⟩
          exact hsnoedge hxA' hvB' hadj
      let PW : Finset (Fin n × Fin n) := (W ×ˢ W).filter (fun q ↦ q.1 < q.2)
      have htoPair_mem : ∀ x ∈ AXfin, toPair x ∈ PW := fun x hx ↦ by
        obtain ⟨hlt, _, huW, hvW⟩ := htoPair_spec x hx
        simp only [PW, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨huW, hvW⟩, hlt⟩
      have htoPair_inj : Set.InjOn toPair AXfin := fun x₁ hx₁ x₂ hx₂ heq ↦ by
        obtain ⟨h1, hge1⟩ := hAX_idx x₁ hx₁
        obtain ⟨h2, hge2⟩ := hAX_idx x₂ hx₂
        simp only [toPair, h1, h2, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
        have hdiv : edges[x₁.val - (kA + kB + n)] / n = edges[x₂.val - (kA + kB + n)] / n := heq.1
        have hmod : edges[x₁.val - (kA + kB + n)] % n = edges[x₂.val - (kA + kB + n)] % n := heq.2
        have hed : edges[x₁.val - (kA + kB + n)] = edges[x₂.val - (kA + kB + n)] := by
          rw [← Nat.div_add_mod edges[x₁.val - (kA + kB + n)] n,
              ← Nat.div_add_mod edges[x₂.val - (kA + kB + n)] n, hdiv, hmod]
        have hrk1 := (hbij.2 (x₁.val - (kA + kB + n)) h1).2.2
        have hrk2 := (hbij.2 (x₂.val - (kA + kB + n)) h2).2.2
        have hk_eq : x₁.val - (kA + kB + n) = x₂.val - (kA + kB + n) := by
          rw [← hrk1, ← hrk2]; exact congrArg (vbRank G₀) hed
        exact Fin.ext (by omega)
      have hAX_le_PW : AXfin.card ≤ PW.card :=
        Finset.card_le_card_of_injOn toPair htoPair_mem htoPair_inj
      have hPW_card : PW.card = W.card.choose 2 := card_ltPairs_eq_choose W
      have hW_eq : W.card = r := by
        by_contra hne
        have hlt := choose_two_lt_of_lt hr2 (lt_of_le_of_ne hW_le hne)
        omega
      have himg_eq : AXfin.image toPair = PW := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro q hq
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
          exact htoPair_mem x hx
        · rw [Finset.card_image_of_injOn htoPair_inj, hPW_card, hW_eq]
          exact hAXfin_card
      refine ⟨W, ⟨fun u hu v hv huv ↦ ?_, hW_eq⟩⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hq : (u, v) ∈ AXfin.image toPair := by
          rw [himg_eq]
          simp only [PW, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hu, hv⟩, hlt⟩
        obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
        have hadj := (htoPair_spec x hx).2.1
        rwa [hxq] at hadj
      · have hq : (v, u) ∈ AXfin.image toPair := by
          rw [himg_eq]
          simp only [PW, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hv, hu⟩, hgt⟩
        obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
        have hadj := (htoPair_spec x hx).2.1
        rw [hxq] at hadj
        exact fun h ↦ hadj h.symm
    rcases hx₀_AB with hx₀A | hx₀B
    · exact main_step A B hsep hTA hTB hx₀A
    · exact main_step B A hsep.symm hTB hTA hx₀B
  · rintro ⟨R, hR⟩
    obtain ⟨hS_map, hS_eq, hS_inj⟩ := hIndep_pairs R hR
    let S := (R ×ˢ R).filter (fun q ↦ q.1 < q.2)
    let fKA : Fin kA → Fin N := fun i ↦ ⟨i.val, by omega⟩
    let fKB : Fin kB → Fin N := fun i ↦ ⟨kA + i.val, by omega⟩
    let fV : Fin n → Fin N := fun i ↦ ⟨kA + kB + i.val, by omega⟩
    let fER : Fin n × Fin n → Fin N := fun q ↦
      if h : vbRank G₀ (q.1.val * n + q.2.val) < m then
        ⟨kA + kB + n + vbRank G₀ (q.1.val * n + q.2.val), by omega⟩
      else ⟨0, by omega⟩
    have hfKA : Function.Injective fKA := fun _ _ h ↦
      Fin.ext (by simpa [fKA] using congrArg Fin.val h)
    have hfKB : Function.Injective fKB := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [fKB] at this; omega)
    have hfV : Function.Injective fV := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [fV] at this; omega)
    have hfER : Set.InjOn fER S := fun q₁ hq₁ q₂ hq₂ heq ↦ by
      have hm1 := hS_map q₁ hq₁
      have hm2 := hS_map q₂ hq₂
      simp only [fER, hm1, hm2, ↓reduceDIte, Fin.ext_iff] at heq
      have hreq : vbRank G₀ (q₁.1.val * n + q₁.2.val) = vbRank G₀ (q₂.1.val * n + q₂.2.val) := by
        omega
      exact hS_inj hq₁ hq₂ hreq
    let KAfin : Finset (Fin N) := Finset.univ.image fKA
    let KBfin : Finset (Fin N) := Finset.univ.image fKB
    let V_compl : Finset (Fin N) := Rᶜ.image fV
    let ER : Finset (Fin N) := S.image fER
    let Afin : Finset (Fin N) := KAfin ∪ ER
    let Bfin : Finset (Fin N) := KBfin ∪ V_compl
    let Cfin : Finset (Fin N) := (Afin ∪ Bfin)ᶜ
    have hKA_lt' : ∀ x ∈ KAfin, x.val < kA := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact i.isLt
    have hER_ge : ∀ x ∈ ER, kA + kB + n ≤ x.val := fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      simp only [fER, hS_map q hq, ↓reduceDIte]; omega
    have hKB_bounds : ∀ y ∈ KBfin, kA ≤ y.val ∧ y.val < kA + kB := fun y hy ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨by dsimp [fKB]; omega, by dsimp [fKB]; omega⟩
    have hVc_bounds : ∀ y ∈ V_compl, kA + kB ≤ y.val ∧ y.val < kA + kB + n := fun y hy ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨by dsimp [fV]; omega, by dsimp [fV]; omega⟩
    have hd_KE : Disjoint KAfin ER := Finset.disjoint_left.mpr fun x hxK hxE ↦ by
      have := hKA_lt' x hxK; have := hER_ge x hxE; omega
    have hd_KV : Disjoint KBfin V_compl := Finset.disjoint_left.mpr fun y hyK hyV ↦ by
      have := hKB_bounds y hyK; have := hVc_bounds y hyV; omega
    have hd_AB : Disjoint Afin Bfin := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
      rcases Finset.mem_union.mp hxA with hxK | hxE <;>
        rcases Finset.mem_union.mp hxB with hxKB | hxV
      · have := hKA_lt' x hxK; have := hKB_bounds x hxKB; omega
      · have := hKA_lt' x hxK; have := hVc_bounds x hxV; omega
      · have := hER_ge x hxE; have := hKB_bounds x hxKB; omega
      · have := hER_ge x hxE; have := hVc_bounds x hxV; omega
    have hKA_card : KAfin.card = kA := by
      rw [Finset.card_image_of_injective _ hfKA, Finset.card_univ, Fintype.card_fin]
    have hKB_card : KBfin.card = kB := by
      rw [Finset.card_image_of_injective _ hfKB, Finset.card_univ, Fintype.card_fin]
    have hVc_card : V_compl.card = n - r := by
      rw [Finset.card_image_of_injective _ hfV, Finset.card_compl, Fintype.card_fin, hR.card_eq]
    have hER_card : ER.card = r.choose 2 := by
      rw [Finset.card_image_of_injOn hfER, card_ltPairs_eq_choose R, hR.card_eq]
    have hA_card : Afin.card = T := by
      rw [Finset.card_union_of_disjoint hd_KE, hKA_card, hER_card]; omega
    have hB_card : Bfin.card = T := by
      rw [Finset.card_union_of_disjoint hd_KV, hKB_card, hVc_card]; omega
    have hC_card : Cfin.card = cMax := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd_AB,
        hA_card, hB_card, hN_eq]
      omega
    refine ⟨(Afin : Set (Fin N)), (Bfin : Set (Fin N)), (Cfin : Set (Fin N)), ?_, ?_⟩
    · refine SimpleGraph.isBalancedVertexSeparator_iff.mpr ⟨Finset.disjoint_coe.mpr hd_AB,
        Finset.disjoint_coe.mpr (disjoint_compl_right.mono_left Finset.subset_union_left),
        Finset.disjoint_coe.mpr (disjoint_compl_right.mono_left Finset.subset_union_right),
        ?_, ?_, ?_, ?_⟩
      · rw [← Finset.coe_union, Finset.coe_compl, Set.union_compl_self]
      · rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hA_card, hB_card]; omega
      · rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hA_card, hB_card]; omega
      · intro x hxA y hyB hadj_pair
        obtain ⟨_, hadj⟩ := hadj_pair
        rw [Finset.mem_coe] at hxA hyB
        simp only [vbAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
        rcases Finset.mem_union.mp hxA with hxK | hxE <;>
          rcases Finset.mem_union.mp hyB with hyKB | hyV
        · have := hKA_lt' x hxK; have := hKB_bounds y hyKB
          rcases hadj with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
        · have := hKA_lt' x hxK; have := hVc_bounds y hyV
          rcases hadj with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
        · have := hER_ge x hxE; have := hKB_bounds y hyKB
          rcases hadj with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
        · have hx_ge := hER_ge x hxE
          have hy_b := hVc_bounds y hyV
          have hend : vbIsEndpt G₀ (x.val - (kA + kB + n)) (y.val - (kA + kB)) = true := by
            rcases hadj with (((((((h | h) | h) | h) | h) | h) | h) | h)
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · exact h.2
          obtain ⟨q, hqS, hqx⟩ := Finset.mem_image.mp hxE
          obtain ⟨w, hwRc, hwy⟩ := Finset.mem_image.mp hyV
          have hqm := hS_map q hqS
          have hxq_val : x.val - (kA + kB + n) = vbRank G₀ (q.1.val * n + q.2.val) := by
            have := congrArg Fin.val hqx
            simp only [fER, hqm, ↓reduceDIte] at this
            omega
          have hyw_val : y.val - (kA + kB) = w.val := by
            have := congrArg Fin.val hwy
            dsimp [fV] at this
            omega
          rw [hxq_val, hyw_val] at hend
          have hmem := (hisEndpt_iff hqm).mp hend
          change w.val = edges[vbRank G₀ (q.1.val * n + q.2.val)]'hqm / n ∨
            w.val = edges[vbRank G₀ (q.1.val * n + q.2.val)]'hqm % n at hmem
          rw [hS_eq q hqS] at hmem
          have hdiv : (q.1.val * n + q.2.val) / n = q.1.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt q.2.isLt, add_zero]
          have hmod : (q.1.val * n + q.2.val) % n = q.2.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
          rw [hdiv, hmod] at hmem
          simp only [S, Finset.mem_filter, Finset.mem_product] at hqS
          simp only [Finset.mem_compl] at hwRc
          rcases hmem with hw1 | hw2
          · exact hwRc ((Fin.ext hw1).symm ▸ hqS.1.1)
          · exact hwRc ((Fin.ext hw2).symm ▸ hqS.1.2)
    · rw [Set.ncard_coe_finset, hC_card]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- `independentSetToVertexBisection` is computable in polynomial time from
`encodeIndependentSet` to `encodeVertexBisection`. -/
theorem computableInPolyTime_independentSetToVertexBisection :
    ComputableInPolyTime encodeIndependentSet encodeVertexBisection
      independentSetToVertexBisection := by
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbitsI : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I : IndependentSetInstance ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp hbits0
  have hnI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hrI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.2) :=
    computableInPolyTime_target_independentSet
  have hn2I : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1 * I.1.1) :=
    pmul hnI hnI
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  have hisEdge : ComputableInPolyTime enc1 encodeBool
      (fun q : IndependentSetInstance × ℕ ↦ vbIsEdge q.1.1.2 q.2) := by
    have hbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
        (fun q : IndependentSetInstance × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
      pfst.comp hbitsI
    have hn1 : ComputableInPolyTime enc1 unaryUnit
        (fun q : IndependentSetInstance × ℕ ↦ q.1.1.1) := pfst.comp hnI
    have hp1 : ComputableInPolyTime enc1 unaryUnit (fun q : IndependentSetInstance × ℕ ↦ q.2) :=
      psnd
    have hcmp := ((plt hp1 (pmul hn1 hn1)).and
      (plt (pdiv hp1 hn1) (pmod hp1 hn1))).and (pgetD hbits1 hp1).not
    refine hcmp.of_eq fun ⟨⟨G, r⟩, p⟩ ↦ ?_
    by_cases hp : p < G.1 * G.1
    · have hbit := encodeFinGraph_getD_linear G hp
      simp only [vbIsEdge, hp, ↓reduceDIte, decide_true, Bool.true_and, hbit]
    · simp [vbIsEdge, hp]
  have hmI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ (vbEdges I.1.2).length) :=
    (hn2I.count_lt hisEdge).of_eq fun _ ↦ rfl
  have hrank : ComputableInPolyTime enc1 unaryUnit
      (fun q : IndependentSetInstance × ℕ ↦ vbRank q.1.1.2 q.2) :=
    (psnd.count_lt (((pfst.comp pfst).prodMk psnd).comp hisEdge)).of_eq fun _ ↦ rfl
  let enc2 := encodeProdList enc1 unaryUnit
  have hisEndpt : ComputableInPolyTime enc2 encodeBool
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ vbIsEndpt q.1.1.1.2 q.1.2 q.2) := by
    let enc3 := encodeProdList enc2 unaryUnit
    have fI3 : ComputableInPolyTime enc3 encodeIndependentSet (fun t ↦ t.1.1.1) :=
      (pfst.comp pfst).comp pfst
    have fk3 : ComputableInPolyTime enc3 unaryUnit (fun t ↦ t.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have fw3 : ComputableInPolyTime enc3 unaryUnit (fun t ↦ t.1.2) := pfst.comp psnd
    have fp3 : ComputableInPolyTime enc3 unaryUnit (fun t ↦ t.2) := psnd
    have fn3 : ComputableInPolyTime enc3 unaryUnit (fun t ↦ t.1.1.1.1.1) := fI3.comp hnI
    have fIp3 := fI3.prodMk fp3
    have hpred := ((fIp3.comp hisEdge).and (peq (fIp3.comp hrank) fk3)).and
      ((peq fw3 (pdiv fp3 fn3)).or (peq fw3 (pmod fp3 fn3)))
    exact (((pfst.comp pfst).comp hn2I).exists_lt hpred).of_eq fun _ ↦ rfl
  have hchI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.2.choose 2) :=
    (pdiv (pmul hrI (psub hrI (pconst 1))) (pconst 2)).of_eq fun I ↦ by
      simp [Nat.choose_two_right]
  have hcMaxI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.2 + (vbEdges I.1.2).length - I.2.choose 2) :=
    psub (padd hrI hmI) hchI
  have hTI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1 + (vbEdges I.1.2).length + 2) :=
    padd (padd hnI hmI) (pconst 2)
  have hkAI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦
        I.1.1 + (vbEdges I.1.2).length + 2 - I.2.choose 2) :=
    psub hTI hchI
  have hkBI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦
        I.1.1 + (vbEdges I.1.2).length + 2 - (I.1.1 - I.2)) :=
    psub hTI (psub hnI hrI)
  have hNI : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦
        (I.1.1 + (vbEdges I.1.2).length + 2 - I.2.choose 2) +
          (I.1.1 + (vbEdges I.1.2).length + 2 - (I.1.1 - I.2)) +
          I.1.1 + (vbEdges I.1.2).length) :=
    padd (padd (padd hkAI hkBI) hnI) hmI
  have hmain : ComputableInPolyTime encodeIndependentSet encodeVertexBisection vbMain := by
    have fI2 : ComputableInPolyTime enc2 encodeIndependentSet
        (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
    have fu2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
    have fv2 : ComputableInPolyTime enc2 unaryUnit
        (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
    have fn2 := fI2.comp hnI
    have fkA2 := fI2.comp hkAI
    have fkB2 := fI2.comp hkBI
    have fkAB2 := padd fkA2 fkB2
    have fkABn2 := padd fkAB2 fn2
    let inKAc {f : (IndependentSetInstance × ℕ) × ℕ → ℕ}
        (fx : ComputableInPolyTime enc2 unaryUnit f) := plt fx fkA2
    let inKBc {f : (IndependentSetInstance × ℕ) × ℕ → ℕ}
        (fx : ComputableInPolyTime enc2 unaryUnit f) := (ple fkA2 fx).and (plt fx fkAB2)
    let inVc {f : (IndependentSetInstance × ℕ) × ℕ → ℕ}
        (fx : ComputableInPolyTime enc2 unaryUnit f) := (ple fkAB2 fx).and (plt fx fkABn2)
    let inXc {f : (IndependentSetInstance × ℕ) × ℕ → ℕ}
        (fx : ComputableInPolyTime enc2 unaryUnit f) := ple fkABn2 fx
    have hend1 := ((fI2.prodMk (psub fv2 fkABn2)).prodMk (psub fu2 fkAB2)).comp hisEndpt
    have hend2 := ((fI2.prodMk (psub fu2 fkABn2)).prodMk (psub fv2 fkAB2)).comp hisEndpt
    have hadj2 :=
      ((inKAc fu2).and (inKAc fv2)).or ((inKBc fu2).and (inKBc fv2)) |>.or
      ((inKAc fu2).and (inXc fv2)) |>.or ((inXc fu2).and (inKAc fv2)) |>.or
      ((inKBc fu2).and (inVc fv2)) |>.or ((inVc fu2).and (inKBc fv2)) |>.or
      (((inVc fu2).and (inXc fv2)).and hend1) |>.or
      (((inXc fu2).and (inVc fv2)).and hend2)
    have hedge := (peq fu2 fv2).not.and hadj2
    have hrow := (pfst.comp hNI).build_bool_list hedge
    have hbits := hNI.build_flatMap_bool hrow
    have hg : ComputableInPolyTime encodeIndependentSet
        (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
        (fun I ↦
          let N := (I.1.1 + (vbEdges I.1.2).length + 2 - I.2.choose 2) +
            (I.1.1 + (vbEdges I.1.2).length + 2 - (I.1.1 - I.2)) +
            I.1.1 + (vbEdges I.1.2).length
          ((List.range N).flatMap fun u ↦
            (List.range N).map fun v ↦
              decide (u ≠ v) && vbAdjBool I.1.2 I.2 u v).map Sum.inl ++
            (unaryUnit (I.2 + (vbEdges I.1.2).length - I.2.choose 2)).map Sum.inr) := by
      rcases computableInPolyTime_iff.mp (hbits.prodMk hcMaxI) with ⟨M⟩
      exact computableInPolyTime_iff.mpr
        ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
           time := M.time, outputsFun := fun I ↦ by
             simpa [encodeProdList_apply, vbAdjBool] using M.outputsFun I }⟩
    rcases computableInPolyTime_iff.mp hg with ⟨M⟩
    refine computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun I ↦ ?_ }⟩
    have heq : encodeVertexBisection (vbMain I) =
        ((List.range ((I.1.1 + (vbEdges I.1.2).length + 2 - I.2.choose 2) +
            (I.1.1 + (vbEdges I.1.2).length + 2 - (I.1.1 - I.2)) +
            I.1.1 + (vbEdges I.1.2).length)).flatMap fun u ↦
          (List.range ((I.1.1 + (vbEdges I.1.2).length + 2 - I.2.choose 2) +
              (I.1.1 + (vbEdges I.1.2).length + 2 - (I.1.1 - I.2)) +
              I.1.1 + (vbEdges I.1.2).length)).map fun v ↦
            decide (u ≠ v) && vbAdjBool I.1.2 I.2 u v).map Sum.inl ++
          (unaryUnit (I.2 + (vbEdges I.1.2).length - I.2.choose 2)).map Sum.inr := by
      rw [encodeVertexBisection_apply]
      dsimp only [vbMain]
      congr 2
      rw [SimpleGraph.encodeFinGraph_def]
      refine flatMap_finRange_eq_range _ _ _ fun u ↦ ?_
      refine map_finRange_eq_range _ _ _ fun v ↦ ?_
      classical
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true, ne_eq, Fin.ext_iff]
    simpa [heq] using M.outputsFun I
  refine (ComputableInPolyTime.ite (peq hrI (pconst 0)) (pconst yesWitnessVertexBisection)
    (ComputableInPolyTime.ite (peq hrI (pconst 1))
      (ComputableInPolyTime.ite (ple (pconst 1) hnI)
        (pconst yesWitnessVertexBisection) (pconst noWitnessVertexBisection))
      (ComputableInPolyTime.ite (plt hnI hrI) (pconst noWitnessVertexBisection)
        (ComputableInPolyTime.ite (plt hmI hchI) (pconst noWitnessVertexBisection) hmain)))).of_eq
    fun I ↦ ?_
  dsimp only [independentSetToVertexBisection]
  by_cases hr0 : I.2 = 0
  · simp [hr0]
  · by_cases hr1 : I.2 = 1
    · by_cases hn1 : 1 ≤ I.1.1
      · simp [hr1, hn1]
      · simp [hr1, hn1]
    · by_cases hnr : I.1.1 < I.2
      · simp [hr0, hr1, hnr]
      · by_cases hmr : (vbEdges I.1.2).length < I.2.choose 2
        · simp [hr0, hr1, hnr, hmr]
        · simp [hr0, hr1, hnr, hmr]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`vertexBisectionLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_vertexBisection :
    PolyTimeManyOneReducible encodeIndependentSet encodeVertexBisection
      independentSetLanguage vertexBisectionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToVertexBisection, computableInPolyTime_independentSetToVertexBisection,
      fun I ↦ (independentSetToVertexBisection_mem_iff I).symm⟩

/-- `vertexBisectionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeVertexBisection`. -/
theorem vertexBisectionLanguage_isNPHard :
    IsNPHard encodeVertexBisection vertexBisectionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_vertexBisection)

/-- `vertexBisectionLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeVertexBisection`. -/
theorem vertexBisectionLanguage_isNPComplete :
    IsNPComplete encodeVertexBisection vertexBisectionLanguage :=
  isNPComplete_iff.mpr ⟨vertexBisectionLanguage_inNP, vertexBisectionLanguage_isNPHard⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Vertex Bisection**:
`vertexBisectionLanguage` belongs to `InP encodeVertexBisection` if and only if
`InP encodeVertexBisection` and `InNP encodeVertexBisection` coincide on all decision languages over
`VertexBisectionInstance`. -/
theorem inP_vertexBisectionLanguage_iff_eq :
    InP encodeVertexBisection vertexBisectionLanguage ↔
      {S : Set VertexBisectionInstance | InP encodeVertexBisection S} =
        {S : Set VertexBisectionInstance | InNP encodeVertexBisection S} :=
  vertexBisectionLanguage_isNPComplete.inP_iff_eq

end Computability
