module

public import PaperLib.Computability.Complexity.DirectedClique.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$ and $\Sigma_2^{\mathrm{P}}$ Upper Bounds for Directed Clique

Establishes unconditional $\mathrm{NP}$ and $\Sigma_2^{\mathrm{P}}$ membership for directed clique
and tournament clique decision problems, building on
`PaperLib.Computability.Complexity.DirectedClique.Basic`:

1. **Fixed-threshold $\mathrm{NP}$ upper bounds**:
   unconditional $\mathrm{NP}$-membership for every fixed threshold `t : ℕ`
   (`fixedDirectedCliqueLanguage_inNP`, `fixedTournamentCliqueLanguage_inNP`) via
   adjacency-matrix linear-order witnesses and fixed-arity tuple verification.
2. **Variable-threshold $\Sigma_2^{\mathrm{P}}$ upper bounds**:
   unconditional $\Sigma_2^{\mathrm{P}}$-membership for variable threshold `t`
   (`directedCliqueLanguage_inSigma2P`, `tournamentFinDigraphCliqueLanguage_inSigma2P`,
   `tournamentCliqueLanguage_inSigma2P`).

## Main declarations

- `Computability.fixedDirectedCliqueLanguage_inNP`
- `Computability.fixedTournamentCliqueLanguage_inNP`
- `Computability.directedCliqueLanguage_inSigma2P`
- `Computability.tournamentFinDigraphCliqueLanguage_inSigma2P`
- `Computability.tournamentCliqueLanguage_inSigma2P`

## References

* Grzegorz Gutowski, Mikołaj Rams, *A Note on the Complexity of Directed Clique*,
  arXiv:2602.11773 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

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

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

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

private lemma pfinAny [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → Bool),
      (∀ i, ComputableInPolyTime ea encodeBool (f i)) →
      ComputableInPolyTime ea encodeBool (fun x ↦ (List.finRange m).any fun i ↦ f i x)
  | 0, _, _ => (pconst false).of_eq fun _ ↦ by simp
  | _ + 1, f, hf =>
    ((hf 0).or (pfinAny (fun i ↦ f i.succ) (fun i ↦ hf i.succ))).of_eq fun x ↦ by
      rw [List.finRange_succ, List.any_cons, List.any_map]; rfl

end LocalCombinators

private def isLinearOrderBits (n : ℕ) (w : List Bool) : Bool :=
  ((List.range n).all fun i ↦ !(w.getD (i * n + i) false)) &&
  ((List.range n).all fun i ↦ (List.range n).all fun j ↦ (List.range n).all fun k ↦
    !(w.getD (i * n + j) false && w.getD (j * n + k) false) || w.getD (i * n + k) false) &&
  ((List.range n).all fun i ↦ (List.range n).all fun j ↦
    decide (i = j) || w.getD (i * n + j) false || w.getD (j * n + i) false)

private lemma computableInPolyTime_isLinearOrderBits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {nFn : α → ℕ} {wFn : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nFn)
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) wFn) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isLinearOrderBits (nFn x) (wFn x)) := by
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hirr : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (nFn x)).all fun i ↦ !((wFn x).getD (i * nFn x + i) false)) := by
    have hx : ComputableInPolyTime enc1 ea Prod.fst := pfst
    have hi : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
    exact hn.forall_lt (pgetD (hx.comp hw) (padd (pmul hi (hx.comp hn)) hi)).not
  have htri : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (nFn x)).all fun i ↦ (List.range (nFn x)).all fun j ↦
        decide (i = j) || (wFn x).getD (i * nFn x + j) false ||
          (wFn x).getD (j * nFn x + i) false) := by
    have hx : ComputableInPolyTime enc2 ea (fun q ↦ q.1.1) := pfst.comp pfst
    have hi : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hj : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
    have hN := hx.comp hn
    have hW := hx.comp hw
    have hij := pgetD hW (padd (pmul hi hN) hj)
    have hji := pgetD hW (padd (pmul hj hN) hi)
    exact hn.forall_lt ((pfst.comp hn).forall_lt (((peq hi hj).or hij).or hji))
  have htr : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (nFn x)).all fun i ↦ (List.range (nFn x)).all fun j ↦
        (List.range (nFn x)).all fun k ↦
          !((wFn x).getD (i * nFn x + j) false && (wFn x).getD (j * nFn x + k) false) ||
            (wFn x).getD (i * nFn x + k) false) := by
    have hx : ComputableInPolyTime enc3 ea (fun q ↦ q.1.1.1) :=
      pfst.comp (pfst.comp pfst)
    have hi : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) :=
      pfst.comp (pfst.comp psnd)
    have hj : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hk : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.2) := psnd
    have hN := hx.comp hn
    have hW := hx.comp hw
    have hij := pgetD hW (padd (pmul hi hN) hj)
    have hjk := pgetD hW (padd (pmul hj hN) hk)
    have hik := pgetD hW (padd (pmul hi hN) hk)
    exact hn.forall_lt ((pfst.comp hn).forall_lt
      (((pfst.comp pfst).comp hn).forall_lt (((hij.and hjk).not).or hik)))
  exact ((hirr.and htr).and htri).of_eq fun _ ↦ rfl

private noncomputable def encodeLinearOrder (n : ℕ) (l : LinearOrder (Fin n)) : List Bool :=
  Digraph.encodeFinDigraph ⟨n, Digraph.ofLinearOrder l⟩

private lemma length_encodeLinearOrder (n : ℕ) (l : LinearOrder (Fin n)) :
    (encodeLinearOrder n l).length = n * n :=
  Digraph.length_encodeFinDigraph ⟨n, Digraph.ofLinearOrder l⟩

private lemma getD_encodeLinearOrder_eq_true_iff {n : ℕ} (l : LinearOrder (Fin n)) (i j : Fin n) :
    (encodeLinearOrder n l).getD (i.val * n + j.val) false = true ↔ @LT.lt (Fin n) l.toLT i j :=
  (Digraph.encodeFinDigraph_getD_eq_true_iff ⟨n, Digraph.ofLinearOrder l⟩ i j).trans
    (Digraph.ofLinearOrder_adj l i j)

private lemma isLinearOrderBits_encodeLinearOrder (n : ℕ) (l : LinearOrder (Fin n)) :
    isLinearOrderBits n (encodeLinearOrder n l) = true := by
  simp only [isLinearOrderBits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
  refine ⟨⟨fun i hi ↦ ?_, fun i hi j hj k hk ↦ ?_⟩, fun i hi j hj ↦ ?_⟩
  · by_contra hnt
    have hlt := (getD_encodeLinearOrder_eq_true_iff l ⟨i, hi⟩ ⟨i, hi⟩).mp
      (Bool.eq_true_of_not_eq_false hnt)
    exact @lt_irrefl (Fin n) l.toPreorder ⟨i, hi⟩ hlt
  · by_cases hij : (encodeLinearOrder n l).getD (i * n + j) false = true
    · by_cases hjk : (encodeLinearOrder n l).getD (j * n + k) false = true
      · right
        have h1 := (getD_encodeLinearOrder_eq_true_iff l ⟨i, hi⟩ ⟨j, hj⟩).mp hij
        have h2 := (getD_encodeLinearOrder_eq_true_iff l ⟨j, hj⟩ ⟨k, hk⟩).mp hjk
        exact (getD_encodeLinearOrder_eq_true_iff l ⟨i, hi⟩ ⟨k, hk⟩).mpr
          (@lt_trans (Fin n) l.toPreorder ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ h1 h2)
      · left; right; exact Bool.eq_false_iff.mpr hjk
    · left; left; exact Bool.eq_false_iff.mpr hij
  · by_cases heq : i = j
    · left; left; exact heq
    · rcases @lt_or_gt_of_ne (Fin n) l ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext_iff.not.mpr heq) with hlt | hgt
      · left; right; exact (getD_encodeLinearOrder_eq_true_iff l ⟨i, hi⟩ ⟨j, hj⟩).mpr hlt
      · right; exact (getD_encodeLinearOrder_eq_true_iff l ⟨j, hj⟩ ⟨i, hi⟩).mpr hgt

@[instance_reducible]
private def linearOrderOfBits (n : ℕ) (w : List Bool) (hw : isLinearOrderBits n w = true) :
    LinearOrder (Fin n) := by
  have hspec := hw
  simp only [isLinearOrderBits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨hirr, htr⟩, htot⟩
  let R : Fin n → Fin n → Bool := fun i j ↦ w.getD (i.val * n + j.val) false
  have hR_irr : ∀ i : Fin n, R i i = false := fun i ↦ hirr i.val i.isLt
  have hR_trans : ∀ {i j k : Fin n}, R i j = true → R j k = true → R i k = true := by
    intro i j k hij hjk
    rcases htr i.val i.isLt j.val j.isLt k.val k.isLt with (h | h) | h
    · exact absurd hij (Bool.eq_false_iff.mp h)
    · exact absurd hjk (Bool.eq_false_iff.mp h)
    · exact h
  have hR_tot : ∀ {i j : Fin n}, i ≠ j → R i j = true ∨ R j i = true := by
    intro i j hne
    rcases htot i.val i.isLt j.val j.isLt with (heq | hij) | hji
    · exact (hne (Fin.ext heq)).elim
    · exact .inl hij
    · exact .inr hji
  exact
    { le := fun i j ↦ i = j ∨ R i j = true
      lt := fun i j ↦ R i j = true
      le_refl := fun _ ↦ .inl rfl
      le_trans := fun i j k hij hjk ↦ by
        rcases hij with rfl | hij
        · exact hjk
        · rcases hjk with rfl | hjk
          · exact .inr hij
          · exact .inr (hR_trans hij hjk)
      lt_iff_le_not_ge := fun i j ↦ by
        refine ⟨fun hij ↦ ⟨.inr hij, ?_⟩, fun ⟨hij, hn⟩ ↦ ?_⟩
        · intro hle
          rcases hle with heq | hji
          · rw [← heq] at hij
            exact Bool.noConfusion ((hR_irr j).symm.trans hij)
          · exact Bool.noConfusion ((hR_irr i).symm.trans (hR_trans hij hji))
        · exact hij.resolve_left fun heq ↦ hn (.inl heq.symm)
      le_antisymm := fun i j hij hji ↦ by
        rcases hij with rfl | hij
        · rfl
        · rcases hji with rfl | hji
          · rfl
          · exact absurd (hR_trans hij hji) (by simp [hR_irr i])
      le_total := fun i j ↦ by
        by_cases h : i = j
        · exact .inl (.inl h)
        · exact (hR_tot h).imp .inr .inr
      toDecidableLE := fun i j ↦ inferInstanceAs (Decidable (i = j ∨ R i j = true))
      toDecidableEq := inferInstance
      toDecidableLT := fun i j ↦ inferInstanceAs (Decidable (R i j = true))
      min := fun i j ↦ if i = j ∨ R i j = true then i else j
      max := fun i j ↦ if i = j ∨ R i j = true then j else i
      compare := fun i j ↦
        @compareOfLessAndEq (Fin n) i j { lt := fun a b ↦ R a b = true }
          (inferInstanceAs (Decidable (R i j = true))) inferInstance
      min_def := fun _ _ ↦ rfl
      max_def := fun _ _ ↦ rfl
      compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

private lemma linearOrderOfBits_lt_iff (n : ℕ) (w : List Bool) (hw : isLinearOrderBits n w = true)
    (i j : Fin n) :
    @LT.lt (Fin n) (linearOrderOfBits n w hw).toLT i j ↔ w.getD (i.val * n + j.val) false = true :=
  Iff.rfl

private lemma backedgeGraph_congr_lt {V : Type*} (D : Digraph V) (l₁ l₂ : LinearOrder V)
    (h : ∀ u v : V, @LT.lt V l₁.toLT u v ↔ @LT.lt V l₂.toLT u v) :
    D.backedgeGraph l₁ = D.backedgeGraph l₂ := by
  ext u v; simp only [Digraph.backedgeGraph_adj, h]

private noncomputable def backedgeAdjBits (I : Digraph.FinDigraph) (w : List Bool)
    (u v : ℕ) : Bool :=
  let n := I.1
  let bits := Digraph.encodeFinDigraph I
  (w.getD (u * n + v) false && bits.getD (v * n + u) false) ||
    (w.getD (v * n + u) false && bits.getD (u * n + v) false)

private lemma backedgeAdjBits_eq_true_iff (I : Digraph.FinDigraph) (w : List Bool)
    (hw : isLinearOrderBits I.1 w = true) (u v : Fin I.1) :
    backedgeAdjBits I w u.val v.val = true ↔
      (I.2.backedgeGraph (linearOrderOfBits I.1 w hw)).Adj u v := by
  simp only [backedgeAdjBits, Bool.or_eq_true, Bool.and_eq_true, Digraph.backedgeGraph_adj,
    linearOrderOfBits_lt_iff, Digraph.encodeFinDigraph_getD_eq_true_iff]

private lemma computableInPolyTime_backedgeAdjBits {α αΓ : Type}
    {ea : α → List αΓ} {digFn : α → Digraph.FinDigraph} {wFn : α → List Bool}
    {uFn vFn : α → ℕ}
    (hdig : ComputableInPolyTime ea Digraph.encodeFinDigraph digFn)
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) wFn)
    (hu : ComputableInPolyTime ea unaryUnit uFn)
    (hv : ComputableInPolyTime ea unaryUnit vFn) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ backedgeAdjBits (digFn x) (wFn x) (uFn x) (vFn x)) :=
  let hN := hdig.comp computableInPolyTime_numVertices_finDigraph
  let hbits := hdig.comp computableInPolyTime_finDigraph_bits
  let huv := padd (pmul hu hN) hv
  let hvu := padd (pmul hv hN) hu
  ((pgetD hw huv).and (pgetD hbits hvu)).or ((pgetD hw hvu).and (pgetD hbits huv))

private abbrev VecCode (α : Type) : ℕ → Type
  | 0 => α
  | m + 1 => VecCode α m × ℕ

private abbrev VecAlpha (αΓ : Type) : ℕ → Type
  | 0 => αΓ
  | m + 1 => VecAlpha αΓ m ⊕ Unit

private instance instFiniteVecAlpha {αΓ : Type} [Finite αΓ] :
    ∀ m : ℕ, Finite (VecAlpha αΓ m)
  | 0 => inferInstance
  | m + 1 => by
    have := instFiniteVecAlpha (αΓ := αΓ) m
    exact inferInstance

private def encodeVecCode {α αΓ : Type} (ea : α → List αΓ) :
    (m : ℕ) → VecCode α m → List (VecAlpha αΓ m)
  | 0, x => ea x
  | m + 1, (u, v) => encodeProdList (encodeVecCode ea m) unaryUnit (u, v)

private def vecRoot {α : Type} : (m : ℕ) → VecCode α m → α
  | 0, x => x
  | m + 1, (u, _) => vecRoot m u

private def vecGet {α : Type} : {m : ℕ} → VecCode α m → Fin m → ℕ
  | 0, _, i => Fin.elim0 i
  | m + 1, (u, v), i => if hi : i.val < m then vecGet u ⟨i.val, hi⟩ else v

private def mkVecCode {α : Type} : (m : ℕ) → α → (Fin m → ℕ) → VecCode α m
  | 0, x, _ => x
  | m + 1, x, f => (mkVecCode m x (fun i ↦ f i.castSucc), f (Fin.last m))

private lemma vecRoot_mkVecCode {α : Type} (x : α) :
    ∀ (m : ℕ) (f : Fin m → ℕ), vecRoot m (mkVecCode m x f) = x
  | 0, _ => rfl
  | m + 1, f => vecRoot_mkVecCode x m (fun i ↦ f i.castSucc)

private lemma vecGet_mkVecCode {α : Type} (x : α) :
    ∀ (m : ℕ) (f : Fin m → ℕ) (i : Fin m), vecGet (mkVecCode m x f) i = f i
  | 0, _, i => Fin.elim0 i
  | m + 1, f, i => by
    dsimp only [mkVecCode, vecGet]
    by_cases hi : i.val < m
    · rw [dite_eq_left hi, vecGet_mkVecCode x m]
      rfl
    · rw [dite_eq_right hi]
      have hlast : Fin.last m = i := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      rw [hlast]

private lemma computableInPolyTime_vecRoot {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ∀ m : ℕ, ComputableInPolyTime (encodeVecCode ea m) ea (vecRoot m)
  | 0 => computableInPolyTime_id ea
  | m + 1 => pfst.comp (computableInPolyTime_vecRoot ea m)

private lemma computableInPolyTime_vecGet {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ∀ {m : ℕ} (i : Fin m), ComputableInPolyTime (encodeVecCode ea m) unaryUnit (fun u ↦ vecGet u i)
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    by_cases hi : i.val < m
    · exact (pfst.comp (computableInPolyTime_vecGet ea ⟨i.val, hi⟩)).of_eq fun ⟨u, v⟩ ↦ by
        simp [vecGet, hi]
    · exact psnd.of_eq fun ⟨u, v⟩ ↦ by simp [vecGet, hi]

private def forallVecLT {α : Type} (bound : α → ℕ) :
    (m : ℕ) → (VecCode α m → Bool) → α → Bool
  | 0, P, x => P x
  | m + 1, P, x =>
    forallVecLT bound m (fun u ↦ (List.range (bound (vecRoot m u))).all fun v ↦ P (u, v)) x

private lemma forallVecLT_eq_true_iff {α : Type} (bound : α → ℕ) :
    ∀ (m : ℕ) (P : VecCode α m → Bool) (x : α),
      forallVecLT bound m P x = true ↔
        ∀ f : Fin m → ℕ, (∀ i, f i < bound x) → P (mkVecCode m x f) = true
  | 0, P, x => by
    simp only [forallVecLT, mkVecCode]
    exact ⟨fun h _ _ ↦ h, fun h ↦ h (Fin.elim0) (fun i ↦ Fin.elim0 i)⟩
  | m + 1, P, x => by
    rw [forallVecLT, forallVecLT_eq_true_iff bound m]
    constructor
    · intro h f hf
      have hf' := h (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
      rw [vecRoot_mkVecCode] at hf'
      simp only [List.all_eq_true, List.mem_range] at hf'
      exact hf' (f (Fin.last m)) (hf (Fin.last m))
    · intro h f hf
      rw [vecRoot_mkVecCode]
      simp only [List.all_eq_true, List.mem_range]
      intro v hv
      let g : Fin (m + 1) → ℕ := Fin.snoc f v
      have hg : ∀ i : Fin (m + 1), g i < bound x := by
        intro i
        cases i using Fin.lastCases with
        | last => simpa [g] using hv
        | cast j => simpa [g] using hf j
      have hmk : mkVecCode (m + 1) x g = (mkVecCode m x f, v) := by
        dsimp only [mkVecCode]
        congr 1
        · congr 1; funext j; simp [g]
        · simp [g]
      simpa [hmk] using h g hg

private lemma computableInPolyTime_forallVecLT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {bound : α → ℕ} (hbound : ComputableInPolyTime ea unaryUnit bound) :
    ∀ {m : ℕ} {P : VecCode α m → Bool},
      ComputableInPolyTime (encodeVecCode ea m) encodeBool P →
      ComputableInPolyTime ea encodeBool (forallVecLT bound m P)
  | 0, _, hP => hP
  | m + 1, P, hP => by
    have hprev := ((computableInPolyTime_vecRoot ea m).comp hbound).forall_lt hP
    change ComputableInPolyTime ea encodeBool
      (forallVecLT bound m (fun u ↦ (List.range (bound (vecRoot m u))).all fun v ↦ P (u, v)))
    exact computableInPolyTime_forallVecLT (m := m) hbound (hprev.of_eq fun _ ↦ rfl)

private noncomputable def noCliqueTuple (m : ℕ)
    (u : VecCode (Digraph.FinDigraph × List Bool) m) : Bool :=
  (List.finRange m).any fun i ↦ (List.finRange m).any fun j ↦
    decide (i.val < j.val) &&
      (decide (vecGet u i = vecGet u j) ||
        !(backedgeAdjBits (vecRoot m u).1 (vecRoot m u).2 (vecGet u i) (vecGet u j)))

private lemma computableInPolyTime_noCliqueTuple (m : ℕ) :
    ComputableInPolyTime
      (encodeVecCode (encodeProdList Digraph.encodeFinDigraph (id : List Bool → List Bool)) m)
      encodeBool (noCliqueTuple m) := by
  let ea0 := encodeProdList Digraph.encodeFinDigraph (id : List Bool → List Bool)
  let enc := encodeVecCode ea0 m
  have hroot : ComputableInPolyTime enc ea0 (vecRoot m) := computableInPolyTime_vecRoot ea0 m
  refine pfinAny _ fun i ↦ pfinAny _ fun j ↦ ?_
  have hi := computableInPolyTime_vecGet ea0 i
  have hj := computableInPolyTime_vecGet ea0 j
  have hback := computableInPolyTime_backedgeAdjBits (hroot.comp pfst) (hroot.comp psnd) hi hj
  exact (pconst (decide (i.val < j.val))).and ((peq hi hj).or hback.not)

private lemma cliqueFree_iff_forallVecLT_noCliqueTuple (I : Digraph.FinDigraph) (w : List Bool)
    (hw : isLinearOrderBits I.1 w = true) (k : ℕ) :
    (I.2.backedgeGraph (linearOrderOfBits I.1 w hw)).CliqueFree (k + 2) ↔
      forallVecLT (fun p : Digraph.FinDigraph × List Bool ↦ p.1.1) (k + 2)
        (noCliqueTuple (k + 2)) (I, w) = true := by
  let G := I.2.backedgeGraph (linearOrderOfBits I.1 w hw)
  rw [forallVecLT_eq_true_iff]
  constructor
  · intro hcf f hf
    by_contra hfalse
    have hnot : ¬ (noCliqueTuple (k + 2) (mkVecCode (k + 2) (I, w) f) = true) := hfalse
    simp only [noCliqueTuple, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, vecRoot_mkVecCode,
      vecGet_mkVecCode, true_and] at hnot
    push Not at hnot
    let g : Fin (k + 2) → Fin I.1 := fun i ↦ ⟨f i, hf i⟩
    have hinj : Function.Injective g := by
      intro i j hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.ext_iff.not.mp hne) with hlt | hlt
      · exact (hnot i j hlt).1 (congrArg Fin.val hij)
      · exact (hnot j i hlt).1 (congrArg Fin.val hij.symm)
    let s : Finset (Fin I.1) := Finset.univ.image g
    have hcard : s.card = k + 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hclique : G.IsClique (s : Set (Fin I.1)) := by
      intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hne : i ≠ j := fun heq ↦ hab (congrArg g heq)
      rcases Nat.lt_or_gt_of_ne (Fin.ext_iff.not.mp hne) with hlt | hlt
      · exact (backedgeAdjBits_eq_true_iff I w hw (g i) (g j)).mp
          (Bool.eq_true_of_not_eq_false (hnot i j hlt).2)
      · exact ((backedgeAdjBits_eq_true_iff I w hw (g j) (g i)).mp
          (Bool.eq_true_of_not_eq_false (hnot j i hlt).2)).symm
    exact hcf s ⟨hclique, hcard⟩
  · intro h s hs
    have hcard : Fintype.card ↥s = k + 2 := by rw [Fintype.card_coe, hs.card_eq]
    let e : Fin (k + 2) ≃ ↥s := (Fintype.equivFinOfCardEq hcard).symm
    let f : Fin (k + 2) → ℕ := fun i ↦ (e i).val.val
    have hf : ∀ i, f i < I.1 := fun i ↦ (e i).val.isLt
    have hok := h f hf
    simp only [noCliqueTuple, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, vecRoot_mkVecCode,
      vecGet_mkVecCode, true_and] at hok
    rcases hok with ⟨i, j, hij, heq | hnotadj⟩
    · have hij_ne : i ≠ j := Fin.ext_iff.not.mpr (Nat.ne_of_lt hij)
      exact hij_ne (e.injective (Subtype.ext (Fin.ext heq)))
    · have hij_ne : i ≠ j := Fin.ext_iff.not.mpr (Nat.ne_of_lt hij)
      have hne : (e i).val ≠ (e j).val := fun hval ↦ hij_ne (e.injective (Subtype.ext hval))
      have hadj : G.Adj (e i).val (e j).val := hs.isClique (e i).property (e j).property hne
      have hbit := (backedgeAdjBits_eq_true_iff I w hw (e i).val (e j).val).mpr hadj
      exact Bool.noConfusion (hbit.symm.trans hnotadj)

/-- **Unconditional $\mathrm{NP}$-Membership of Fixed-$t$ Directed Clique**:
for every `t : ℕ`, `fixedDirectedCliqueLanguage t` belongs to `Computability.InNP` under
`Digraph.encodeFinDigraph`. -/
theorem fixedDirectedCliqueLanguage_inNP (t : ℕ) :
    InNP Digraph.encodeFinDigraph (fixedDirectedCliqueLanguage t) := by
  cases t with
  | zero =>
    rw [fixedDirectedCliqueLanguage_zero_eq_empty]
    exact (InP.empty Digraph.encodeFinDigraph).inNP
  | succ k =>
    cases k with
    | zero => exact fixedDirectedCliqueLanguage_one_inP.inNP
    | succ k' =>
      let t' := k' + 2
      let V : Digraph.FinDigraph × List Bool → Bool := fun p ↦
        isLooplessBits Prod.fst p && isLinearOrderBits p.1.1 p.2 &&
          forallVecLT (fun q : Digraph.FinDigraph × List Bool ↦ q.1.1) (t' + 1)
            (noCliqueTuple (t' + 1)) p
      have hVP : ComputableInPolyTime
          (encodeProdList Digraph.encodeFinDigraph (id : List Bool → List Bool)) encodeBool V := by
        have hfst : ComputableInPolyTime
            (encodeProdList Digraph.encodeFinDigraph (id : List Bool → List Bool))
            Digraph.encodeFinDigraph Prod.fst :=
          computableInPolyTime_fst Digraph.encodeFinDigraph id
        have hsnd : ComputableInPolyTime
            (encodeProdList Digraph.encodeFinDigraph (id : List Bool → List Bool))
            (id : List Bool → List Bool) Prod.snd :=
          computableInPolyTime_snd Digraph.encodeFinDigraph id
        have hloop := computableInPolyTime_isLooplessBits hfst
        have hN := hfst.comp computableInPolyTime_numVertices_finDigraph
        have hord := computableInPolyTime_isLinearOrderBits hN hsnd
        have hclq :=
          computableInPolyTime_forallVecLT hN (computableInPolyTime_noCliqueTuple (t' + 1))
        exact ((hloop.and hord).and hclq).of_eq fun _ ↦ rfl
      refine inNP_iff.mpr ⟨Polynomial.X, V, hVP, fun I ↦ ?_⟩
      rw [mem_fixedDirectedCliqueLanguage_iff]
      simp only [Polynomial.eval_X, Digraph.length_encodeFinDigraph]
      constructor
      · rintro ⟨hloop, -, hle⟩
        obtain ⟨l, hl⟩ := Digraph.directedCliqueNum_le_iff.mp hle
        refine ⟨encodeLinearOrder I.1 l, (length_encodeLinearOrder I.1 l).le, ?_⟩
        have hord : isLinearOrderBits I.1 (encodeLinearOrder I.1 l) = true :=
          isLinearOrderBits_encodeLinearOrder I.1 l
        have hcf :
            (I.2.backedgeGraph (linearOrderOfBits I.1 (encodeLinearOrder I.1 l) hord)).CliqueFree
              (t' + 1) := by
          rw [backedgeGraph_congr_lt I.2 _ l fun u v ↦ by
            rw [linearOrderOfBits_lt_iff, getD_encodeLinearOrder_eq_true_iff]]
          exact hl
        have hloopB : isLooplessBits Prod.fst (I, encodeLinearOrder I.1 l) = true :=
          (isLooplessBits_eq_true_iff Prod.fst _).mpr hloop
        have hclqB := (cliqueFree_iff_forallVecLT_noCliqueTuple I (encodeLinearOrder I.1 l) hord
          (t' - 1)).mp (by simpa [t'] using hcf)
        simp only [V, Bool.and_eq_true]
        exact ⟨⟨hloopB, hord⟩, by simpa [t'] using hclqB⟩
      · rintro ⟨w, _, hV⟩
        simp only [V, Bool.and_eq_true] at hV
        rcases hV with ⟨⟨hloopB, hord⟩, hclqB⟩
        have hloop : I.2.IsLoopless := (isLooplessBits_eq_true_iff Prod.fst (I, w)).mp hloopB
        have hcf : (I.2.backedgeGraph (linearOrderOfBits I.1 w hord)).CliqueFree (t' + 1) :=
          (cliqueFree_iff_forallVecLT_noCliqueTuple I w hord (t' - 1)).mpr
            (by simpa [t'] using hclqB)
        exact ⟨hloop, Nat.succ_pos _, Digraph.directedCliqueNum_le_of_cliqueFree _ hcf⟩

/-- **Unconditional $\mathrm{NP}$-Membership of Fixed-$t$ Tournament Clique**:
for every `t : ℕ`, `fixedTournamentCliqueLanguage t` belongs to `Computability.InNP` under
`Digraph.encodeTournamentFinDigraph`. -/
theorem fixedTournamentCliqueLanguage_inNP (t : ℕ) :
    InNP Digraph.encodeTournamentFinDigraph (fixedTournamentCliqueLanguage t) := by
  have hred : PolyTimeManyOneReducible Digraph.encodeTournamentFinDigraph Digraph.encodeFinDigraph
      (fixedTournamentCliqueLanguage t) (fixedDirectedCliqueLanguage t) := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val, computableInPolyTime_tournamentToFinDigraph, fun T ↦ ?_⟩
    simp [T.property.isLoopless]
  exact (fixedDirectedCliqueLanguage_inNP t).of_manyOneReducible hred

private lemma filter_range_getD_length_eq_card {n : ℕ} (v : List Bool) :
    ((List.range n).filter fun i ↦ v.getD i false).length =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ v.getD i.val false = true).card := by
  have hfr : ((List.finRange n).filter fun i ↦ v.getD i.val false).length =
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ v.getD i.val false = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext i; simp
  have hmap : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfr, ← hmap, List.filter_map, List.length_map]; rfl

private lemma cliqueFree_iff_forall_subset_not_clique {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.CliqueFree (k + 1) ↔
      ∀ s : Finset V, ¬ (k + 1 ≤ s.card ∧ G.IsClique (s : Set V)) := by
  constructor
  · rintro hcf s ⟨hle, hclique⟩
    obtain ⟨s₀, hs₀, hcard⟩ := Finset.exists_subset_card_eq hle
    exact hcf s₀ ⟨hclique.subset hs₀, hcard⟩
  · intro h s hs
    exact h s ⟨hs.card_eq.ge, hs.isClique⟩

/-- **Unconditional $\Sigma_2^{\mathrm{P}}$-Membership of Variable-Threshold Directed Clique**:
`directedCliqueLanguage` belongs to `Computability.InSigma2P` under `encodeDirectedClique`. -/
theorem directedCliqueLanguage_inSigma2P :
    InSigma2P encodeDirectedClique directedCliqueLanguage := by
  let encU := encodeProdList encodeDirectedClique (id : List Bool → List Bool)
  let encUV := encodeProdList encU (id : List Bool → List Bool)
  let V : (DirectedCliqueInstance × List Bool) × List Bool → Bool := fun q ↦
    let I := q.1.1.1
    let t := q.1.1.2
    let u := q.1.2
    let v := q.2
    let n := I.1
    isLooplessBits (fun p : DirectedCliqueInstance × List Bool ↦ p.1.1) q.1 &&
      decide (0 < t) &&
      isLinearOrderBits n u &&
      !(decide (t + 1 ≤ ((List.range n).filter fun i ↦ v.getD i false).length) &&
        ((List.range n).all fun i ↦ (List.range n).all fun j ↦
          !(decide (i ≠ j) && v.getD i false && v.getD j false) ||
            backedgeAdjBits I u i j))
  have hVP : ComputableInPolyTime encUV encodeBool V := by
    have hUV : ComputableInPolyTime encUV encU Prod.fst :=
      computableInPolyTime_fst encU (id : List Bool → List Bool)
    have hv : ComputableInPolyTime encUV (id : List Bool → List Bool) Prod.snd :=
      computableInPolyTime_snd encU (id : List Bool → List Bool)
    have hx : ComputableInPolyTime encUV encodeDirectedClique (fun q ↦ q.1.1) :=
      hUV.comp (computableInPolyTime_fst encodeDirectedClique (id : List Bool → List Bool))
    have hu : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
      hUV.comp (computableInPolyTime_snd encodeDirectedClique (id : List Bool → List Bool))
    have hdig : ComputableInPolyTime encUV Digraph.encodeFinDigraph (fun q ↦ q.1.1.1) :=
      hx.comp computableInPolyTime_digraph_directedClique
    have ht : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.2) :=
      hx.comp computableInPolyTime_target_directedClique
    have hn : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.1.1) :=
      hx.comp computableInPolyTime_numVertices_directedClique
    have hloop := hUV.comp (computableInPolyTime_isLooplessBits
      ((computableInPolyTime_fst encodeDirectedClique (id : List Bool → List Bool)).comp
        computableInPolyTime_digraph_directedClique))
    have hpos := plt (pconst 0) ht
    have hord := computableInPolyTime_isLinearOrderBits hn hu
    have hcnt : ComputableInPolyTime encUV unaryUnit
        (fun q ↦ ((List.range q.1.1.1.1).filter fun i ↦ q.2.getD i false).length) :=
      hn.count_lt (pgetD (pfst.comp hv) psnd)
    have hsz := ple (padd ht (pconst 1)) hcnt
    let encI := encodeProdList encUV unaryUnit
    let encIJ := encodeProdList encI unaryUnit
    have hq2 : ComputableInPolyTime encIJ encUV (fun r ↦ r.1.1) := pfst.comp pfst
    have hi2 : ComputableInPolyTime encIJ unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
    have hj2 : ComputableInPolyTime encIJ unaryUnit (fun r ↦ r.2) := psnd
    have hne := (peq hi2 hj2).not
    have hvi := pgetD (hq2.comp hv) hi2
    have hvj := pgetD (hq2.comp hv) hj2
    have hback := computableInPolyTime_backedgeAdjBits (hq2.comp hdig) (hq2.comp hu) hi2 hj2
    have hclq := hn.forall_lt ((pfst.comp hn).forall_lt (((hne.and hvi).and hvj).not.or hback))
    exact (((hloop.and hpos).and hord).and (hsz.and hclq).not).of_eq fun _ ↦ rfl
  refine inSigma2P_iff.mpr ⟨Polynomial.X, Polynomial.X, V, hVP, fun ⟨I, t⟩ ↦ ?_⟩
  rw [mem_directedCliqueLanguage_iff]
  simp only [Polynomial.eval_X, length_encodeDirectedClique]
  constructor
  · rintro ⟨hloop, hpos, hle⟩
    obtain ⟨l, hl⟩ := Digraph.directedCliqueNum_le_iff.mp hle
    refine ⟨encodeLinearOrder I.1 l,
      (length_encodeLinearOrder I.1 l).trans_le (Nat.le_add_right _ _), fun v _ ↦ ?_⟩
    have hloopB :
        isLooplessBits (fun p : DirectedCliqueInstance × List Bool ↦ p.1.1)
          ((I, t), encodeLinearOrder I.1 l) = true :=
      (isLooplessBits_eq_true_iff _ _).mpr hloop
    have hord : isLinearOrderBits I.1 (encodeLinearOrder I.1 l) = true :=
      isLinearOrderBits_encodeLinearOrder I.1 l
    have hcf : (I.2.backedgeGraph (linearOrderOfBits I.1 (encodeLinearOrder I.1 l) hord)).CliqueFree
        (t + 1) := by
      rw [backedgeGraph_congr_lt I.2 _ l fun a b ↦ by
        rw [linearOrderOfBits_lt_iff, getD_encodeLinearOrder_eq_true_iff]]
      exact hl
    let s : Finset (Fin I.1) := Finset.univ.filter fun i ↦ v.getD i.val false = true
    have hnot : ¬ (t + 1 ≤ s.card ∧
        (I.2.backedgeGraph (linearOrderOfBits I.1 (encodeLinearOrder I.1 l) hord)).IsClique
          (s : Set (Fin I.1))) :=
      (cliqueFree_iff_forall_subset_not_clique _ t).mp hcf s
    have hnotB : (decide (t + 1 ≤ ((List.range I.1).filter fun i ↦ v.getD i false).length) &&
        ((List.range I.1).all fun i ↦ (List.range I.1).all fun j ↦
          !(decide (i ≠ j) && v.getD i false && v.getD j false) ||
            backedgeAdjBits I (encodeLinearOrder I.1 l) i j)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, filter_range_getD_length_eq_card]
      by_cases hcard : t + 1 ≤ s.card
      · right
        apply Bool.eq_false_iff.mpr
        have hnc : ¬ (I.2.backedgeGraph
            (linearOrderOfBits I.1 (encodeLinearOrder I.1 l) hord)).IsClique
            (s : Set (Fin I.1)) := fun hc ↦ hnot ⟨hcard, hc⟩
        simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe] at hnc
        push Not at hnc
        rcases hnc with ⟨i, hi, j, hj, hne, hnadj⟩
        have hi' : v.getD i.val false = true := (Finset.mem_filter.mp hi).2
        have hj' : v.getD j.val false = true := (Finset.mem_filter.mp hj).2
        intro hall
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not] at hall
        rcases hall i.val i.isLt j.val j.isLt with ((h1 | h2) | h3) | hb
        · exact h1 (Fin.ext_iff.not.mp hne)
        · exact Bool.noConfusion (hi'.symm.trans h2)
        · exact Bool.noConfusion (hj'.symm.trans h3)
        · exact hnadj ((backedgeAdjBits_eq_true_iff I (encodeLinearOrder I.1 l) hord i j).mp hb)
      · exact .inl hcard
    dsimp only [V]
    rw [hloopB, decide_eq_true hpos, hord, hnotB]
    rfl
  · rintro ⟨u, _, hV⟩
    have h0 := hV [] (Nat.zero_le _)
    simp only [V, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h0
    rcases h0 with ⟨⟨⟨hloopB, hpos⟩, hord⟩, _⟩
    have hloop : I.2.IsLoopless :=
      (isLooplessBits_eq_true_iff (fun p : DirectedCliqueInstance × List Bool ↦ p.1.1)
        ((I, t), u)).mp hloopB
    refine ⟨hloop, hpos, Digraph.directedCliqueNum_le_of_cliqueFree (linearOrderOfBits I.1 u hord)
      (fun s hs ↦ ?_)⟩
    let v : List Bool := (List.finRange I.1).map fun i ↦ decide (i ∈ s)
    have hv_len : v.length ≤ I.1 * I.1 + t := by
      have hn_le : I.1 ≤ I.1 * I.1 := by
        cases h0 : I.1 with
        | zero => simp
        | succ m =>
          have : 1 ≤ m + 1 := Nat.succ_pos m
          calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ this
      simpa [v] using hn_le.trans (Nat.le_add_right _ t)
    have hv_getD (i : Fin I.1) : v.getD i.val false = decide (i ∈ s) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by simp [v, i.isLt]), Option.getD_some]
      simp [v]
    have hVv := hV v hv_len
    simp only [V, hloopB, decide_eq_true hpos, hord, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, true_and] at hVv
    have hcard_eq : ((List.range I.1).filter fun i ↦ v.getD i false).length = s.card := by
      rw [filter_range_getD_length_eq_card]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_getD i, decide_eq_true_eq]
    rcases hVv with hlt | hno
    · exact hlt (hcard_eq ▸ hs.card_eq.ge)
    · have hnot : ¬ (((List.range I.1).all fun i ↦ (List.range I.1).all fun j ↦
          !(decide (i ≠ j) && v.getD i false && v.getD j false) ||
            backedgeAdjBits I u i j) = true) := by
        intro htrue; exact Bool.noConfusion (htrue.symm.trans hno)
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
      push Not at hnot
      rcases hnot with ⟨i, hi, j, hj, hbad⟩
      rcases hbad with ⟨⟨⟨hne, hvi⟩, hvj⟩, hnotadj⟩
      have hviT : v.getD i false = true := by
        cases hv : v.getD i false with
        | false => exact (hvi (by simpa [List.getD_eq_getElem?_getD] using hv)).elim
        | true => rfl
      have hvjT : v.getD j false = true := by
        cases hv : v.getD j false with
        | false => exact (hvj (by simpa [List.getD_eq_getElem?_getD] using hv)).elim
        | true => rfl
      have hi_mem : ⟨i, hi⟩ ∈ s := decide_eq_true_iff.mp ((hv_getD ⟨i, hi⟩).symm.trans hviT)
      have hj_mem : ⟨j, hj⟩ ∈ s := decide_eq_true_iff.mp ((hv_getD ⟨j, hj⟩).symm.trans hvjT)
      have hadj := hs.isClique hi_mem hj_mem (Fin.ext_iff.not.mpr hne)
      have hbit := (backedgeAdjBits_eq_true_iff I u hord ⟨i, hi⟩ ⟨j, hj⟩).mpr hadj
      exact hnotadj hbit

/-- **Unconditional $\Sigma_2^{\mathrm{P}}$-Membership of `tournamentFinDigraphCliqueLanguage`**:
deciding `directedCliqueNum ≤ t` on tournament pairs `(⟨n, D⟩, t)` belongs to
`Computability.InSigma2P` under `encodeDirectedClique`. -/
theorem tournamentFinDigraphCliqueLanguage_inSigma2P :
    InSigma2P encodeDirectedClique tournamentFinDigraphCliqueLanguage := by
  rw [tournamentFinDigraphCliqueLanguage_eq_inter]
  have hT_inP : InP encodeDirectedClique
      {I : DirectedCliqueInstance | I.1.2.IsTournament} :=
    isTournamentFinDigraphLanguage_inP.of_manyOneReducible
      (polyTimeManyOneReducible_iff.mpr
        ⟨Prod.fst, computableInPolyTime_digraph_directedClique, fun _ ↦ Iff.rfl⟩)
  exact directedCliqueLanguage_inSigma2P.inter_inP hT_inP

/-- **Unconditional $\Sigma_2^{\mathrm{P}}$-Membership of Variable-Threshold Tournament Clique**:
`tournamentCliqueLanguage` belongs to `Computability.InSigma2P` under `encodeTournamentClique`.
-/
theorem tournamentCliqueLanguage_inSigma2P :
    InSigma2P encodeTournamentClique tournamentCliqueLanguage := by
  have hmap : ComputableInPolyTime encodeTournamentClique encodeDirectedClique
      (fun I : TournamentCliqueInstance ↦ (I.1.val, I.2)) :=
    (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode
      fun ⟨T, t⟩ ↦ by
        simp [Digraph.encodeTournamentFinDigraph_def]
  have hred : PolyTimeManyOneReducible encodeTournamentClique encodeDirectedClique
      tournamentCliqueLanguage tournamentFinDigraphCliqueLanguage := by
    refine polyTimeManyOneReducible_iff.mpr ⟨fun I ↦ (I.1.val, I.2), hmap, fun I ↦ ?_⟩
    simp [I.1.property]
  exact tournamentFinDigraphCliqueLanguage_inSigma2P.of_manyOneReducible hred

end Computability
