module

public import PaperLib.Computability.Complexity.InducedPathPacking.BoundedCover

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Subcubic Bipartite Twin-Free Gadget Graph for Induced $P_3$ Packing

Constructs the gadget graph `coreGraph I` on `Fin (coreNumVerts I)` with target packing size
`coreTargetK I` from a canonical 3-bounded occurrence instance `I`, proves that `coreGraph I` is
bipartite, has maximum degree at most `3`, and has no adjacent true twins, establishes the forward
and backward induced $P_3$-packing equivalence with `I.HasExactCover` under `CoreX3C I`, and
proves polynomial-time computability of the vertex count, target, and encoded graph bits.

## Main declarations

- `Computability.coreNumVerts`, `Computability.coreTargetK`, `Computability.coreGraph`
- `Computability.coreGraph_isBipartite`, `Computability.coreGraph_maxDeg_le`,
  `Computability.coreGraph_hasNoAdjacentTrueTwins`
- `Computability.coreGraph_pack_forward`, `Computability.coreGraph_pack_backward`
- `Computability.computableInPolyTime_coreNumVerts`,
  `Computability.computableInPolyTime_coreTargetK`,
  `Computability.computableInPolyTime_encodeCoreGraph`

## References

* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *Geodesic packing in graphs*, arXiv:2210.15325
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace Computability

/-! ### Local `ArrayMachine` Combinators -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

/-! ### Gadget Construction, Structural Bounds, and Packing Equivalence -/

/-- Total number of vertices `6 * coreM I + 11 * coreN I` in `coreGraph I`. -/
def coreNumVerts (I : ExactThreeCoverInstance) : ℕ :=
  6 * coreM I + 11 * coreN I

/-- Target induced-$P_3$ packing count `2 * coreM I + 11 * (coreN I / 3)`. -/
def coreTargetK (I : ExactThreeCoverInstance) : ℕ :=
  2 * coreM I + 11 * (coreN I / 3)

private def isElemColor1 (d off : ℕ) : Bool :=
  if d = 3 then decide (6 ≤ off) else decide (off = 1 ∨ off = 3 ∨ off = 6 ∨ off = 9)

private def isColor1 (I : ExactThreeCoverInstance) (u : ℕ) : Bool :=
  let b := 6 * coreM I
  if u < b then decide (4 ≤ u % 6)
  else isElemColor1 (degE I ((u - b) / 11)) ((u - b) % 11)

private def tripIntDirBool (k₁ k₂ : ℕ) : Bool :=
  (decide (k₁ = 4) && (decide (k₂ = 0) || decide (k₂ = 1) || decide (k₂ = 3))) ||
  (decide (k₁ = 5) && (decide (k₂ = 2) || decide (k₂ = 3)))

private def elemIntDirBool (d k₁ k₂ : ℕ) : Bool :=
  if d = 3 then
    (decide (k₁ = 6) && (decide (k₂ = 0) || decide (k₂ = 3))) ||
    (decide (k₁ = 7) && (decide (k₂ = 1) || decide (k₂ = 4))) ||
    (decide (k₁ = 8) && (decide (k₂ = 2) || decide (k₂ = 5))) ||
    ((decide (k₁ = 9) || decide (k₁ = 10)) &&
      (decide (k₂ = 3) || decide (k₂ = 4) || decide (k₂ = 5)))
  else
    (decide (k₁ = 1) && (decide (k₂ = 0) || (decide (d = 2) && decide (k₂ = 2)))) ||
    (decide (k₁ = 3) && (decide (k₂ = 2) || decide (k₂ = 4))) ||
    (decide (k₁ = 6) && (decide (k₂ = 5) || decide (k₂ = 7))) ||
    (decide (k₁ = 9) && (decide (k₂ = 8) || decide (k₂ = 10)))

private def lOff (d t : ℕ) : ℕ := if d = 3 then t else if t = 0 then 0 else 4

private def pOff (d t : ℕ) : ℕ := if d = 3 then 6 + t else if t = 0 then 1 else 3

private def xOff (d t : ℕ) : ℕ := if d = 3 then 3 + t else 2

private def lVert (I : ExactThreeCoverInstance) (e t : ℕ) : ℕ :=
  6 * coreM I + 11 * e + lOff (degE I e) t

private def pVert (I : ExactThreeCoverInstance) (e t : ℕ) : ℕ :=
  6 * coreM I + 11 * e + pOff (degE I e) t

private def xVert (I : ExactThreeCoverInstance) (e t : ℕ) : ℕ :=
  6 * coreM I + 11 * e + xOff (degE I e) t

private def uVert (I : ExactThreeCoverInstance) (e t : ℕ) : ℕ :=
  6 * occJ I e t + occR I e t

private def dirEdgeTriple (I : ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  let b := 6 * coreM I
  decide (u < b) && decide (v < b) && decide (u / 6 = v / 6) && tripIntDirBool (u % 6) (v % 6)

private def dirEdgeElemInt (I : ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  let b := 6 * coreM I; let nV := coreNumVerts I
  decide (b ≤ u) && decide (u < nV) && decide (b ≤ v) && decide (v < nV) &&
    decide ((u - b) / 11 = (v - b) / 11) &&
    elemIntDirBool (degE I ((u - b) / 11)) ((u - b) % 11) ((v - b) % 11)

private def dirEdgeElemExt (I : ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  let b := 6 * coreM I; let nV := coreNumVerts I
  decide (b ≤ u) && decide (u < nV) &&
    let e := (u - b) / 11; let ou := (u - b) % 11; let d := degE I e
    if d = 3 then
      (decide (ou = 6) && decide (v = 6 * occJ I e 0 + occR I e 0)) ||
      (decide (ou = 7) && decide (v = 6 * occJ I e 1 + occR I e 1)) ||
      (decide (ou = 8) && decide (v = 6 * occJ I e 2 + occR I e 2))
    else
      (decide (ou = 1) && decide (v = 6 * occJ I e 0 + occR I e 0)) ||
      (decide (d = 2) && decide (ou = 3) && decide (v = 6 * occJ I e 1 + occR I e 1))

private def coreDirEdge (I : ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  dirEdgeTriple I u v || dirEdgeElemInt I u v || dirEdgeElemExt I u v

private def coreAdj (I : ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  coreDirEdge I u v || coreDirEdge I v u

/-- The subcubic bipartite twin-free gadget graph associated with `I`. -/
def coreGraph (I : ExactThreeCoverInstance) : SimpleGraph (Fin (coreNumVerts I)) where
  Adj u v := u ≠ v ∧ coreAdj I u.val v.val = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (Bool.or_comm (coreDirEdge I _ _) _).trans h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩


private def elemTwoOut (d k : ℕ) : ℕ × ℕ :=
  if d = 3 then if k = 6 then (0, 3) else if k = 7 then (1, 4) else if k = 8 then (2, 5) else (3, 4)
  else if k = 3 then (2, 4) else if k = 6 then (5, 7) else (8, 10)

private lemma elemTwoOut_spec : ∀ d : Fin 4, ∀ k : Fin 11, 1 ≤ d.val →
    isElemColor1 d.val k.val = true → (d.val = 3 ∨ k.val ≠ 1) →
    let p := elemTwoOut d.val k.val
    p.1 < 11 ∧ p.2 < 11 ∧ p.1 ≠ p.2 ∧
      elemIntDirBool d.val k.val p.1 = true ∧ elemIntDirBool d.val k.val p.2 = true := by decide

private def tripIntNbrs (k : ℕ) : List ℕ :=
  (List.range 6).filter fun j ↦ tripIntDirBool k j || tripIntDirBool j k

private lemma tripIntNbrs_len : ∀ k : Fin 6,
    (tripIntNbrs k.val).length ≤ (if k.val < 3 then 2 else 3) := by decide

private def elemHasExt (d k : ℕ) : Bool :=
  (decide (d = 3) && (decide (k = 6) || decide (k = 7) || decide (k = 8))) ||
  (!(decide (d = 3)) && (decide (k = 1) || (decide (d = 2) && decide (k = 3))))

private def elemIntNbrs (d k : ℕ) : List ℕ :=
  (List.range 11).filter fun j ↦ elemIntDirBool d k j || elemIntDirBool d j k

private lemma elemIntNbrs_len : ∀ d : Fin 4, ∀ k : Fin 11, 1 ≤ d.val →
    (elemIntNbrs d.val k.val).length + (if elemHasExt d.val k.val then 1 else 0) ≤ 3 := by decide

private lemma elemHasExt_pOff : ∀ d : Fin 4, ∀ t : Fin 3, 1 ≤ d.val → t.val < d.val →
    elemHasExt d.val (pOff d.val t.val) = true := by decide

private lemma tripIntDirBool_props : ∀ k₁ k₂ : Fin 6, tripIntDirBool k₁.val k₂.val = true →
    4 ≤ k₁.val ∧ k₂.val < 4 := by decide

private lemma tripIntDirBool_two : ∀ k : Fin 6, 4 ≤ k.val →
    ∃ a b : Fin 6, a ≠ b ∧ tripIntDirBool k.val a.val = true ∧
        tripIntDirBool k.val b.val = true := by
  decide

private lemma elemIntDirBool_props : ∀ d : Fin 4, ∀ k₁ k₂ : Fin 11, 1 ≤ d.val →
    elemIntDirBool d.val k₁.val k₂.val = true →
    isElemColor1 d.val k₁.val = true ∧ isElemColor1 d.val k₂.val = false := by decide

private lemma elemIntDirBool_one_zero :
    ∀ d : Fin 4, 1 ≤ d.val → d.val ≠ 3 → elemIntDirBool d.val 1 0 = true := by decide

private lemma off_bounds : ∀ d : Fin 4, ∀ t : Fin 3,
    lOff d.val t.val < 11 ∧ pOff d.val t.val < 11 ∧ xOff d.val t.val < 11 := by decide

private lemma off_distinct : ∀ d : Fin 4, ∀ t : Fin 3,
    lOff d.val t.val ≠ pOff d.val t.val ∧ lOff d.val t.val ≠ xOff d.val t.val ∧
      pOff d.val t.val ≠ xOff d.val t.val := by decide

private lemma lOff_ne_other : ∀ d : Fin 4, ∀ t₁ t₂ : Fin 3, t₁.val < d.val → t₂.val < d.val →
    t₁ ≠ t₂ → lOff d.val t₁.val ≠ lOff d.val t₂.val ∧ lOff d.val t₁.val ≠ pOff d.val t₂.val ∧
      lOff d.val t₁.val ≠ xOff d.val t₂.val := by decide

private lemma off_color : ∀ d : Fin 4, ∀ t : Fin 3, 1 ≤ d.val → t.val < d.val →
    isElemColor1 d.val (lOff d.val t.val) = false ∧
        isElemColor1 d.val (pOff d.val t.val) = true := by decide

private lemma pOff_inj : ∀ d : Fin 4, ∀ t₁ t₂ : Fin 3, t₁.val < d.val → t₂.val < d.val →
    pOff d.val t₁.val = pOff d.val t₂.val → t₁ = t₂ := by decide

private lemma elemIntDirBool_lOff : ∀ d : Fin 4, ∀ t : Fin 3, ∀ k : Fin 11,
    1 ≤ d.val → t.val < d.val → elemIntDirBool d.val k.val (lOff d.val t.val) = true →
    k.val = pOff d.val t.val := by decide

private lemma elemIntDirBool_pOff : ∀ d : Fin 4, ∀ t : Fin 3, ∀ k : Fin 11,
    1 ≤ d.val → t.val < d.val → elemIntDirBool d.val (pOff d.val t.val) k.val = true →
    k.val = lOff d.val t.val ∨ (2 ≤ d.val ∧ k.val = xOff d.val t.val) := by decide

private lemma lOff_pOff_adj : ∀ d : Fin 4, ∀ t : Fin 3, 1 ≤ d.val → t.val < d.val →
    (elemIntDirBool d.val (lOff d.val t.val) (pOff d.val t.val) ||
     elemIntDirBool d.val (pOff d.val t.val) (lOff d.val t.val)) = true := by decide

private lemma elem_div_mod (I : ExactThreeCoverInstance) (e o : ℕ) (ho : o < 11) :
    let b := 6 * coreM I; let v := b + 11 * e + o
    b ≤ v ∧ (e < coreN I → v < coreNumVerts I) ∧ (v - b) / 11 = e ∧ (v - b) % 11 = o := by
  dsimp only [coreNumVerts]; exact ⟨by omega, fun _ ↦ by omega, by omega, by omega⟩

private lemma uVert_lt {I : ExactThreeCoverInstance} (hI : CoreX3C I) {e t : ℕ}
    (he : e < coreN I) (ht : t < degE I e) : uVert I e t < 6 * coreM I := by
  have := occJ_lt_and_occR_lt hI he ht; dsimp only [uVert]; omega

private lemma dirEdgeElemExt_spec {I : ExactThreeCoverInstance} (hI : CoreX3C I) {u v : ℕ}
    (h : dirEdgeElemExt I u v = true) :
    6 * coreM I ≤ u ∧ u < coreNumVerts I ∧ ∃ t < degE I ((u - 6 * coreM I) / 11),
      v = uVert I ((u - 6 * coreM I) / 11) t ∧
      occJ I ((u - 6 * coreM I) / 11) t < coreM I ∧
      occR I ((u - 6 * coreM I) / 11) t < 3 ∧
      (u - 6 * coreM I) % 11 = pOff (degE I ((u - 6 * coreM I) / 11)) t := by
  simp only [dirEdgeElemExt, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hbu, hu⟩, hc⟩
  have hel : (u - 6 * coreM I) / 11 < coreN I := by dsimp only [coreNumVerts] at hu; omega
  have hdeg := degE_pos_le_three I ((u - 6 * coreM I) / 11)
  have ret : ∀ t < degE I ((u - 6 * coreM I) / 11), v = uVert I ((u - 6 * coreM I) / 11) t →
      (u - 6 * coreM I) % 11 = pOff (degE I ((u - 6 * coreM I) / 11)) t →
      6 * coreM I ≤ u ∧ u < coreNumVerts I ∧ ∃ t < degE I ((u - 6 * coreM I) / 11),
        v = uVert I ((u - 6 * coreM I) / 11) t ∧
        occJ I ((u - 6 * coreM I) / 11) t < coreM I ∧
        occR I ((u - 6 * coreM I) / 11) t < 3 ∧
        (u - 6 * coreM I) % 11 = pOff (degE I ((u - 6 * coreM I) / 11)) t := fun t ht hv ho ↦
    let ⟨hJ, hR⟩ := occJ_lt_and_occR_lt hI hel ht; ⟨hbu, hu, t, ht, hv, hJ, hR, ho⟩
  by_cases hd : degE I ((u - 6 * coreM I) / 11) = 3 <;>
    simp only [hd, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  · rcases hc with (⟨ho, hv⟩ | ⟨ho, hv⟩) | ⟨ho, hv⟩ <;>
      [exact ret 0 (by omega) hv (by simp [pOff, hd, ho]);
       exact ret 1 (by omega) hv (by simp [pOff, hd, ho]);
       exact ret 2 (by omega) hv (by simp [pOff, hd, ho])]
  · rcases hc with ⟨ho, hv⟩ | ⟨⟨_, ho⟩, hv⟩ <;>
      [exact ret 0 hdeg.1 hv (by simp [pOff, hd, ho]);
       exact ret 1 (by omega) hv (by simp [pOff, hd, ho])]

private lemma dirEdgeElemExt_of_occ {I : ExactThreeCoverInstance} {u t : ℕ}
    (hbu : 6 * coreM I ≤ u) (hu : u < coreNumVerts I) (ht : t < degE I ((u - 6 * coreM I) / 11))
    (ho : (u - 6 * coreM I) % 11 = pOff (degE I ((u - 6 * coreM I) / 11)) t) :
    dirEdgeElemExt I u (uVert I ((u - 6 * coreM I) / 11) t) = true := by
  by_cases hd : degE I ((u - 6 * coreM I) / 11) = 3
  · simp only [pOff, hd, ↓reduceIte] at ho
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
      simp [dirEdgeElemExt, uVert, hbu, hu, hd, ho]
  · have hdeg := degE_pos_le_three I ((u - 6 * coreM I) / 11)
    simp only [pOff, hd, ↓reduceIte] at ho
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp [dirEdgeElemExt, uVert, hbu, hu, hd, ho]
    · have hd2 : degE I ((u - 6 * coreM I) / 11) = 2 := by omega
      simp [dirEdgeElemExt, uVert, hbu, hu, hd2, ho]

private lemma coreDirEdge_color {I : ExactThreeCoverInstance} (hI : CoreX3C I) {u v : ℕ}
    (h : coreDirEdge I u v = true) :
    u < coreNumVerts I ∧ v < coreNumVerts I ∧ isColor1 I u = true ∧ isColor1 I v = false := by
  simp only [coreDirEdge, Bool.or_eq_true] at h; rcases h with (ht | hi) | he
  · simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨⟨hu, hv⟩, _⟩, hc⟩
    have hp := tripIntDirBool_props ⟨u % 6, Nat.mod_lt _ (by decide)⟩
      ⟨v % 6, Nat.mod_lt _ (by decide)⟩ hc
    dsimp only at hp
    exact ⟨by dsimp [coreNumVerts]; omega, by dsimp [coreNumVerts]; omega,
      by simp [isColor1, hu]; omega, by simp [isColor1, hv]; omega⟩
  · simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with ⟨⟨⟨⟨⟨_, hu⟩, _⟩, hv⟩, hblk⟩, hc⟩
    have hdeg := degE_pos_le_three I ((u - 6 * coreM I) / 11)
    have hp := elemIntDirBool_props ⟨degE I ((u - 6 * coreM I) / 11), by omega⟩
      ⟨(u - 6 * coreM I) % 11, Nat.mod_lt _ (by decide)⟩
      ⟨(v - 6 * coreM I) % 11, Nat.mod_lt _ (by decide)⟩ hdeg.1 hc
    dsimp only at hp
    exact ⟨hu, hv, by simp [isColor1, show ¬ u < 6 * coreM I by omega, hp.1],
      by simp [isColor1, show ¬ v < 6 * coreM I by omega, ← hblk, hp.2]⟩
  · obtain ⟨_, hu, t, ht, hv, _, hR, ho⟩ := dirEdgeElemExt_spec hI he
    have hdeg := degE_pos_le_three I ((u - 6 * coreM I) / 11)
    have hoc := off_color ⟨degE I ((u - 6 * coreM I) / 11), by omega⟩ ⟨t, by omega⟩ hdeg.1 ht
    dsimp only at hoc; have hvb : v < 6 * coreM I := by dsimp [uVert] at hv; omega
    refine ⟨hu, by dsimp [coreNumVerts]; omega,
      by simp [isColor1, show ¬ u < 6 * coreM I by omega, ho, hoc.2], ?_⟩
    simp only [isColor1, hvb, ↓reduceIte, decide_eq_false_iff_not]; dsimp [uVert] at hv; omega

private lemma coreGraph_adj_iff {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    {u v : Fin (coreNumVerts I)} : (coreGraph I).Adj u v ↔ coreAdj I u.val v.val = true := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq; simp only [coreAdj, Bool.or_self] at h
  have hc := coreDirEdge_color hI h; rw [hc.2.2.1] at hc; exact Bool.noConfusion hc.2.2.2

/-- `coreGraph I` is bipartite whenever `CoreX3C I`. -/
theorem coreGraph_isBipartite {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    (coreGraph I).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨if isColor1 I v.val then 1 else 0, by split_ifs <;> decide⟩)
    fun {u v} hadj ↦ by
      rw [coreGraph_adj_iff hI, coreAdj, Bool.or_eq_true] at hadj
      rcases hadj with h | h <;> have hc := coreDirEdge_color hI h <;>
        [rw [hc.2.2.1, hc.2.2.2]; rw [hc.2.2.2, hc.2.2.1]] <;> decide⟩

private lemma dirEdgeElemInt_of_dirBool {I : ExactThreeCoverInstance} {e k₁ k₂ : ℕ}
    (he : e < coreN I) (hk₁ : k₁ < 11) (hk₂ : k₂ < 11)
    (hc : elemIntDirBool (degE I e) k₁ k₂ = true) :
    dirEdgeElemInt I (6 * coreM I + 11 * e + k₁) (6 * coreM I + 11 * e + k₂) = true := by
  have h1 := elem_div_mod I e k₁ hk₁; have h2 := elem_div_mod I e k₂ hk₂
  simpa [dirEdgeElemInt, h1.1, h1.2.1 he, h2.1, h2.2.1 he, h1.2.2.1, h2.2.2.1, h1.2.2.2,
    h2.2.2.2] using hc

private lemma coreDirEdge_two_nbrs {I : ExactThreeCoverInstance} (hI : CoreX3C I) {u : ℕ}
    (hu : u < coreNumVerts I) (hc : isColor1 I u = true) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ coreDirEdge I u w₁ = true ∧ coreDirEdge I u w₂ = true := by
  by_cases hub : u < 6 * coreM I
  · simp only [isColor1, hub, ↓reduceIte, decide_eq_true_eq] at hc
    obtain ⟨a, b, hne, ha, hb⟩ := tripIntDirBool_two ⟨u % 6, Nat.mod_lt _ (by decide)⟩ hc
    have mkT : ∀ c : Fin 6, tripIntDirBool (u % 6) c.val = true →
        coreDirEdge I u (6 * (u / 6) + c.val) = true := fun c hc' ↦ by
      simp [coreDirEdge, dirEdgeTriple, hub, show 6 * (u / 6) + c.val < 6 * coreM I by omega,
        show (6 * (u / 6) + c.val) / 6 = u / 6 by omega,
        show (6 * (u / 6) + c.val) % 6 = c.val by omega, hc']
    exact ⟨_, _, fun h ↦ hne (Fin.ext (by omega)), mkT a ha, mkT b hb⟩
  · have hbu : 6 * coreM I ≤ u := by omega
    have he_lt : (u - 6 * coreM I) / 11 < coreN I := by dsimp only [coreNumVerts] at hu; omega
    let e := (u - 6 * coreM I) / 11; let base := 6 * coreM I + 11 * e
    have hdeg := degE_pos_le_three I e; simp only [isColor1, hub, ↓reduceIte] at hc
    have mkI : ∀ k, k < 11 → elemIntDirBool (degE I e) ((u - 6 * coreM I) % 11) k = true →
        coreDirEdge I u (base + k) = true := fun k hk hck ↦ by
      rw [show u = base + (u - 6 * coreM I) % 11 by dsimp [base, e]; omega]
      simp only [coreDirEdge, Bool.or_eq_true]; left; right
      exact dirEdgeElemInt_of_dirBool he_lt (Nat.mod_lt _ (by decide)) hk hck
    by_cases h1 : degE I e ≠ 3 ∧ (u - 6 * coreM I) % 11 = 1
    · obtain ⟨_, _⟩ := occJ_lt_and_occR_lt hI he_lt hdeg.1
      have h0 := elemIntDirBool_one_zero ⟨degE I e, by omega⟩ hdeg.1 h1.1
      dsimp only at h0; dsimp only [e] at h1
      have hex := dirEdgeElemExt_of_occ hbu hu hdeg.1 (by simp [pOff, h1.1, h1.2])
      exact ⟨base + 0, uVert I e 0, by dsimp [base, e, uVert]; omega,
        mkI 0 (by omega) (by rw [h1.2]; exact h0),
        by simp only [coreDirEdge, Bool.or_eq_true]; right; exact hex⟩
    · change isElemColor1 (degE I e) ((u - 6 * coreM I) % 11) = true at hc
      have hok : degE I e = 3 ∨ (u - 6 * coreM I) % 11 ≠ 1 := by
        by_contra hno; push Not at hno; exact h1 hno
      have hp := elemTwoOut_spec ⟨degE I e, by omega⟩
        ⟨(u - 6 * coreM I) % 11, Nat.mod_lt _ (by decide)⟩ hdeg.1 hc hok
      dsimp only at hp
      exact ⟨base + _, base + _, fun h ↦ hp.2.2.1 (by omega),
        mkI _ hp.1 hp.2.2.2.1, mkI _ hp.2.1 hp.2.2.2.2⟩

/-- `coreGraph I` has no adjacent true twins whenever `CoreX3C I`. -/
theorem coreGraph_hasNoAdjacentTrueTwins {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    (coreGraph I).HasNoAdjacentTrueTwins := by
  apply SimpleGraph.hasNoAdjacentTrueTwins_of_isBipartite_of_forall_adj_exists_nontrivial
    (coreGraph_isBipartite hI)
  intro u v hadj; rw [coreGraph_adj_iff hI, coreAdj, Bool.or_eq_true] at hadj
  have pick : ∀ {x y : Fin (coreNumVerts I)}, coreDirEdge I x.val y.val = true →
      ∃ w, (coreGraph I).Adj x w ∧ w ≠ y := fun {x y} hxy ↦ by
    obtain ⟨w₁, w₂, hne, h1, h2⟩ := coreDirEdge_two_nbrs hI x.isLt (coreDirEdge_color hI hxy).2.2.1
    by_cases hw : w₁ = y.val
    · exact ⟨⟨w₂, (coreDirEdge_color hI h2).2.1⟩,
        (coreGraph_adj_iff hI).mpr (by simp [coreAdj, h2]),
        fun h ↦ hne (hw.trans (congrArg Fin.val h).symm)⟩
    · exact ⟨⟨w₁, (coreDirEdge_color hI h1).2.1⟩,
        (coreGraph_adj_iff hI).mpr (by simp [coreAdj, h1]), fun h ↦ hw (congrArg Fin.val h)⟩
  exact hadj.elim (fun h ↦ Or.inl (pick h)) (fun h ↦ Or.inr (pick h))

/-- `coreGraph I` has maximum degree at most `3` whenever `CoreX3C I`. -/
theorem coreGraph_maxDeg_le {I : ExactThreeCoverInstance} (hI : CoreX3C I) :
    (⟨coreNumVerts I, coreGraph I⟩ : SimpleGraph.FinGraph) ∈ maxDegLeFinGraphLanguage 3 := by
  classical
  rw [mem_maxDegLeFinGraphLanguage_iff]; intro v; dsimp only; let G := coreGraph I
  by_cases hvb : v.val < 6 * coreM I
  · let S_int := (G.neighborFinset v).filter fun u ↦
      (dirEdgeTriple I u.val v.val || dirEdgeTriple I v.val u.val) = true
    let S_ext := (G.neighborFinset v).filter fun u ↦ dirEdgeElemExt I u.val v.val = true
    have hunion : G.neighborFinset v = S_int ∪ S_ext := by
      ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · have hadj := (coreGraph_adj_iff hI).mp ((G.mem_neighborFinset v u).mp hu)
        simp only [coreAdj, coreDirEdge, Bool.or_eq_true] at hadj
        rcases hadj with ((ht | hi) | he) | ((ht | hi) | he)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, by simp [ht]⟩)
        · exfalso; simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi; omega
        · exfalso; obtain ⟨_, _⟩ := dirEdgeElemExt_spec hI he; omega
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, by simp [ht]⟩)
        · exfalso; simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi; omega
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, he⟩)
      · rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).1
    have hsub : S_int.image Fin.val ⊆
        ((tripIntNbrs (v.val % 6)).map (6 * (v.val / 6) + ·)).toFinset := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have ht := (Finset.mem_filter.mp hu).2
      simp only [dirEdgeTriple, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨u.val % 6, List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩, by rcases ht with h | h <;> omega⟩)
      rcases ht with h | h <;> simp [h.2]
    have hlen := tripIntNbrs_len ⟨v.val % 6, Nat.mod_lt _ (by decide)⟩; dsimp only at hlen
    have hcard_int : S_int.card ≤ (if v.val % 6 < 3 then 2 else 3) :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
        ((Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simpa using hlen)))
    have hcard_ext : S_ext.card ≤ (if v.val % 6 < 3 then 1 else 0) := by
      by_cases h3 : v.val % 6 < 3
      · simp only [h3, ↓reduceIte]
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        obtain ⟨_, hu₁v, t₁, ht₁, hv₁, _, _, ho₁⟩ :=
          dirEdgeElemExt_spec hI (Finset.mem_filter.mp hu₁).2
        obtain ⟨_, hu₂v, t₂, ht₂, hv₂, _, _, ho₂⟩ :=
          dirEdgeElemExt_spec hI (Finset.mem_filter.mp hu₂).2
        have hel₁ : (u₁.val - 6 * coreM I) / 11 < coreN I := by dsimp [coreNumVerts] at hu₁v; omega
        have hel₂ : (u₂.val - 6 * coreM I) / 11 < coreN I := by dsimp [coreNumVerts] at hu₂v; omega
        obtain ⟨_, _⟩ := occJ_lt_and_occR_lt hI hel₁ ht₁
        obtain ⟨_, _⟩ := occJ_lt_and_occR_lt hI hel₂ ht₂
        have heqv : uVert I ((u₁.val - 6 * coreM I) / 11) t₁ =
            uVert I ((u₂.val - 6 * coreM I) / 11) t₂ := hv₁.symm.trans hv₂
        dsimp only [uVert] at heqv
        obtain ⟨heq, rfl⟩ := occ_inj hI hel₁ hel₂ ht₁ ht₂ (by omega) (by omega)
        rw [← heq] at ho₂; exact Fin.ext (by omega)
      · simp only [h3, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro u hu
        obtain ⟨_, _, _, _, hv, _, hR, _⟩ := dirEdgeElemExt_spec hI (Finset.mem_filter.mp hu).2
        dsimp only [uVert] at hv; omega
    exact (hunion ▸ Finset.card_union_le S_int S_ext).trans
      (by split_ifs at hcard_int hcard_ext <;> omega)
  · let b := 6 * coreM I; let e := (v.val - b) / 11; let k := (v.val - b) % 11; let base :=
      b + 11 * e
    let S_int := (G.neighborFinset v).filter fun u ↦
      (dirEdgeElemInt I u.val v.val || dirEdgeElemInt I v.val u.val) = true
    let S_ext := (G.neighborFinset v).filter fun u ↦ dirEdgeElemExt I v.val u.val = true
    have hunion : G.neighborFinset v = S_int ∪ S_ext := by
      ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · have hadj := (coreGraph_adj_iff hI).mp ((G.mem_neighborFinset v u).mp hu)
        simp only [coreAdj, coreDirEdge, Bool.or_eq_true] at hadj
        rcases hadj with ((ht | hi) | he) | ((ht | hi) | he)
        · exfalso; simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at ht; omega
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, by simp [hi]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, he⟩)
        · exfalso; simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at ht; omega
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, by simp [hi]⟩)
        · exfalso; obtain ⟨_, _, _, _, hvb', _⟩ := dirEdgeElemExt_spec hI he
          dsimp [uVert] at hvb'; omega
      · rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).1
    have hsub : S_int.image Fin.val ⊆
        ((elemIntNbrs (degE I e) k).map (base + ·)).toFinset := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have hi := (Finset.mem_filter.mp hu).2
      simp only [dirEdgeElemInt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u.val - b) % 11, List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩, by
          rcases hi with h | h <;> dsimp only [base, e, b] at h ⊢ <;> omega⟩)
      rcases hi with h | h <;> dsimp only [e, k, b] at h ⊢
      · rw [Bool.or_eq_true]; exact Or.inr (h.1.2 ▸ h.2)
      · rw [Bool.or_eq_true]; exact Or.inl h.2
    have hcard_int : S_int.card ≤ (elemIntNbrs (degE I e) k).length :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
        ((Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp)))
    have hcard_ext : S_ext.card ≤ (if elemHasExt (degE I e) k then 1 else 0) := by
      by_cases hext : elemHasExt (degE I e) k = true
      · simp only [hext, ↓reduceIte]
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
        obtain ⟨_, _, t₁, ht₁, hu₁v, _, _, ho₁⟩ :=
          dirEdgeElemExt_spec hI (Finset.mem_filter.mp hu₁).2
        obtain ⟨_, _, t₂, ht₂, hu₂v, _, _, ho₂⟩ :=
          dirEdgeElemExt_spec hI (Finset.mem_filter.mp hu₂).2
        change t₁ < degE I e at ht₁; change t₂ < degE I e at ht₂
        change (v.val - b) % 11 = pOff (degE I e) t₁ at ho₁
        change (v.val - b) % 11 = pOff (degE I e) t₂ at ho₂
        have hd := degE_pos_le_three I e
        have ht_eq : t₁ = t₂ := congrArg Fin.val (pOff_inj ⟨degE I e, by omega⟩
          ⟨t₁, by omega⟩ ⟨t₂, by omega⟩ ht₁ ht₂ (ho₁.symm.trans ho₂))
        exact Fin.ext (hu₁v.trans (ht_eq ▸ hu₂v.symm))
      · simp only [hext, Bool.false_eq_true, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro u hu
        obtain ⟨_, _, t, ht, _, _, _, ho⟩ := dirEdgeElemExt_spec hI (Finset.mem_filter.mp hu).2
        change t < degE I e at ht; change (v.val - b) % 11 = pOff (degE I e) t at ho
        have hd := degE_pos_le_three I e
        have hok := elemHasExt_pOff ⟨degE I e, by omega⟩ ⟨t, by omega⟩ hd.1 ht
        dsimp only at hok; rw [← ho] at hok; exact hext hok
    have hd := degE_pos_le_three I e
    have hlen := elemIntNbrs_len ⟨degE I e, by omega⟩ ⟨k, Nat.mod_lt _ (by decide)⟩ hd.1
    dsimp only at hlen
    exact (hunion ▸ Finset.card_union_le S_int S_ext).trans (by omega)


private lemma coreAdj_same_color_false {I : ExactThreeCoverInstance} (hI : CoreX3C I) {u v : ℕ}
    (hc : isColor1 I u = isColor1 I v) : coreAdj I u v = false := by
  by_contra h; rw [Bool.not_eq_false, coreAdj, Bool.or_eq_true] at h
  rcases h with h1 | h1 <;> have hcol := coreDirEdge_color hI h1 <;>
    simp [hcol.2.2.1, hcol.2.2.2] at hc

private lemma lVert_spec {I : ExactThreeCoverInstance} {e t : ℕ} (he : e < coreN I)
    (ht : t < degE I e) :
    6 * coreM I ≤ lVert I e t ∧ lVert I e t < coreNumVerts I ∧
    (lVert I e t - 6 * coreM I) / 11 = e ∧
    (lVert I e t - 6 * coreM I) % 11 = lOff (degE I e) t := by
  have hd := degE_pos_le_three I e
  have ho := (off_bounds ⟨degE I e, by omega⟩ ⟨t, by omega⟩).1; dsimp only at ho
  have h := elem_div_mod I e (lOff (degE I e) t) ho; exact ⟨h.1, h.2.1 he, h.2.2⟩

private lemma pVert_spec {I : ExactThreeCoverInstance} {e t : ℕ} (he : e < coreN I)
    (ht : t < degE I e) :
    6 * coreM I ≤ pVert I e t ∧ pVert I e t < coreNumVerts I ∧
    (pVert I e t - 6 * coreM I) / 11 = e ∧
    (pVert I e t - 6 * coreM I) % 11 = pOff (degE I e) t := by
  have hd := degE_pos_le_three I e
  have ho := (off_bounds ⟨degE I e, by omega⟩ ⟨t, by omega⟩).2.1; dsimp only at ho
  have h := elem_div_mod I e (pOff (degE I e) t) ho; exact ⟨h.1, h.2.1 he, h.2.2⟩

private lemma xVert_spec {I : ExactThreeCoverInstance} {e t : ℕ} (he : e < coreN I)
    (ht : t < degE I e) :
    6 * coreM I ≤ xVert I e t ∧ xVert I e t < coreNumVerts I ∧
    (xVert I e t - 6 * coreM I) / 11 = e ∧
    (xVert I e t - 6 * coreM I) % 11 = xOff (degE I e) t := by
  have hd := degE_pos_le_three I e
  have ho := (off_bounds ⟨degE I e, by omega⟩ ⟨t, by omega⟩).2.2; dsimp only at ho
  have h := elem_div_mod I e (xOff (degE I e) t) ho; exact ⟨h.1, h.2.1 he, h.2.2⟩

private lemma coreAdj_elemInt {I : ExactThreeCoverInstance} {e k₁ k₂ : ℕ}
    (he : e < coreN I) (hk₁ : k₁ < 11) (hk₂ : k₂ < 11)
    (hc : (elemIntDirBool (degE I e) k₁ k₂ || elemIntDirBool (degE I e) k₂ k₁) = true) :
    coreAdj I (6 * coreM I + 11 * e + k₁) (6 * coreM I + 11 * e + k₂) = true := by
  rw [Bool.or_eq_true] at hc; rcases hc with h | h
  · simp [coreAdj, coreDirEdge, dirEdgeElemInt_of_dirBool he hk₁ hk₂ h]
  · simp [coreAdj, coreDirEdge, dirEdgeElemInt_of_dirBool he hk₂ hk₁ h]

private lemma coreAdj_elemExt {I : ExactThreeCoverInstance} {e t : ℕ}
    (he : e < coreN I) (ht : t < degE I e) :
    coreAdj I (pVert I e t) (uVert I e t) = true := by
  have hs := pVert_spec he ht
  have hext := dirEdgeElemExt_of_occ hs.1 hs.2.1 (t := t) (by rw [hs.2.2.1]; exact ht)
    (by rw [hs.2.2.1]; exact hs.2.2.2)
  rw [hs.2.2.1] at hext; simp [coreAdj, coreDirEdge, hext]

private lemma coreAdj_triple {I : ExactThreeCoverInstance} {j k₁ k₂ : ℕ} (hj : j < coreM I)
    (hk₁ : k₁ < 6) (hk₂ : k₂ < 6)
    (hc : (tripIntDirBool k₁ k₂ || tripIntDirBool k₂ k₁) = true) :
    coreAdj I (6 * j + k₁) (6 * j + k₂) = true := by
  have htr : ∀ a b, a < 6 → b < 6 → tripIntDirBool a b = true →
      dirEdgeTriple I (6 * j + a) (6 * j + b) = true := fun a b ha hb h ↦ by
    simpa [dirEdgeTriple, show 6 * j + a < 6 * coreM I by omega,
      show 6 * j + b < 6 * coreM I by omega, show (6 * j + a) / 6 = j by omega,
      show (6 * j + b) / 6 = j by omega, show (6 * j + a) % 6 = a by omega,
      show (6 * j + b) % 6 = b by omega] using h
  rw [Bool.or_eq_true] at hc; rcases hc with h | h
  · simp [coreAdj, coreDirEdge, htr _ _ hk₁ hk₂ h]
  · simp [coreAdj, coreDirEdge, htr _ _ hk₂ hk₁ h]

private def mkCoreP3 {I : ExactThreeCoverInstance} (hI : CoreX3C I) (t : ℕ × ℕ × ℕ)
    (ht : t.1 < coreNumVerts I ∧ t.2.1 < coreNumVerts I ∧ t.2.2 < coreNumVerts I ∧
      coreAdj I t.1 t.2.1 = true ∧ coreAdj I t.2.1 t.2.2 = true ∧ t.1 ≠ t.2.2) :
    Σ u v : Fin (coreNumVerts I), (coreGraph I).Walk u v :=
  ⟨⟨t.1, ht.1⟩, ⟨t.2.2, ht.2.2.1⟩,
    SimpleGraph.Walk.cons (v := (⟨t.2.1, ht.2.1⟩ : Fin (coreNumVerts I)))
      ((coreGraph_adj_iff hI).mpr ht.2.2.2.1)
      (SimpleGraph.Walk.cons ((coreGraph_adj_iff hI).mpr ht.2.2.2.2.1) .nil)⟩

private lemma mkCoreP3_induced {I : ExactThreeCoverInstance} (hI : CoreX3C I) (t : ℕ × ℕ × ℕ)
    (ht : t.1 < coreNumVerts I ∧ t.2.1 < coreNumVerts I ∧ t.2.2 < coreNumVerts I ∧
      coreAdj I t.1 t.2.1 = true ∧ coreAdj I t.2.1 t.2.2 = true ∧ t.1 ≠ t.2.2) :
    (mkCoreP3 hI t ht).2.2.IsInducedPath ∧ (mkCoreP3 hI t ht).2.2.length = 2 := by
  refine ⟨(SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff _ _).mpr
    ⟨fun h ↦ ht.2.2.2.2.2 (congrArg Fin.val h), fun hadj ↦ ?_⟩, rfl⟩
  have col_ne : ∀ {x y : ℕ}, coreAdj I x y = true → isColor1 I x ≠ isColor1 I y := fun hxy h ↦
    Bool.noConfusion (hxy.symm.trans (coreAdj_same_color_false hI h))
  have h12 := col_ne ht.2.2.2.1; have h23 := col_ne ht.2.2.2.2.1
  have h13 : isColor1 I t.1 = isColor1 I t.2.2 := by
    cases h1 : isColor1 I t.1 <;> cases h2 : isColor1 I t.2.1 <;>
      cases h3 : isColor1 I t.2.2 <;> simp_all
  exact Bool.noConfusion
    (((coreGraph_adj_iff hI).mp hadj).symm.trans (coreAdj_same_color_false hI h13))

private lemma mkCoreP3_congr {I : ExactThreeCoverInstance} (hI : CoreX3C I) {t₁ t₂ : ℕ × ℕ × ℕ}
    (ht₁ : t₁.1 < coreNumVerts I ∧ t₁.2.1 < coreNumVerts I ∧ t₁.2.2 < coreNumVerts I ∧
      coreAdj I t₁.1 t₁.2.1 = true ∧ coreAdj I t₁.2.1 t₁.2.2 = true ∧ t₁.1 ≠ t₁.2.2)
    (ht₂ : t₂.1 < coreNumVerts I ∧ t₂.2.1 < coreNumVerts I ∧ t₂.2.2 < coreNumVerts I ∧
      coreAdj I t₂.1 t₂.2.1 = true ∧ coreAdj I t₂.2.1 t₂.2.2 = true ∧ t₂.1 ≠ t₂.2.2)
    (heq : t₁ = t₂) : mkCoreP3 hI t₁ ht₁ = mkCoreP3 hI t₂ ht₂ := by subst heq; rfl

private lemma sum_support_card_of_packing {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : G.IsInducedP3Packing (ℱ : Set _)) :
    (ℱ.biUnion fun p ↦ p.2.2.support.toFinset).card = 3 * ℱ.card := by
  have hdisj : (ℱ : Set _).PairwiseDisjoint (fun p : Σ u v : V, G.Walk u v ↦
      p.2.2.support.toFinset) := fun p hp q hq hpq ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
    exact ((SimpleGraph.isInducedP3Packing_def _ _).mp hℱ).2 hp hq hpq w
      (List.mem_toFinset.mp hw₁) (List.mem_toFinset.mp hw₂)
  have hcard3 : ∀ p ∈ ℱ, p.2.2.support.toFinset.card = 3 := fun p hp ↦ by
    have h := ((SimpleGraph.isInducedP3Packing_def _ _).mp hℱ).1 p hp
    rw [List.toFinset_card_of_nodup h.1.isPath.support_nodup,
      SimpleGraph.Walk.length_support, h.2]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard3, Finset.sum_const,
    smul_eq_mul, mul_comm]

private def elemOffTriple (d t o : ℕ) : ℕ × ℕ × ℕ :=
  if d = 3 then
    if o = 9 ∨ o = 10 ∨ o = 3 + t then (9, 3 + t, 10) else (o % 3, 6 + o % 3, 3 + o % 3)
  else if o < 5 then if t = 0 then (2, 3, 4) else (0, 1, 2)
  else if o < 8 then (5, 6, 7) else (8, 9, 10)

private def elemOffTripleOk (d t o : ℕ) : Bool :=
  let p := elemOffTriple d t o
  (decide (o = p.1) || decide (o = p.2.1) || decide (o = p.2.2)) &&
    decide (p.1 < 11) && decide (p.2.1 < 11) && decide (p.2.2 < 11) &&
    decide (p.1 ≠ lOff d t) && decide (p.1 ≠ pOff d t) &&
    decide (p.2.1 ≠ lOff d t) && decide (p.2.1 ≠ pOff d t) &&
    decide (p.2.2 ≠ lOff d t) && decide (p.2.2 ≠ pOff d t) &&
    (elemIntDirBool d p.1 p.2.1 || elemIntDirBool d p.2.1 p.1) &&
    (elemIntDirBool d p.2.1 p.2.2 || elemIntDirBool d p.2.2 p.2.1) &&
    decide (p.1 ≠ p.2.2) &&
    decide (elemOffTriple d t p.1 = p) && decide (elemOffTriple d t p.2.1 = p) &&
    decide (elemOffTriple d t p.2.2 = p)

private lemma elemOffTripleOk_eq_true :
    ∀ d : Fin 4, ∀ t : Fin 3, ∀ o : Fin 11,
      !(decide (1 ≤ d.val) && decide (t.val < d.val) &&
          decide (o.val ≠ lOff d.val t.val) && decide (o.val ≠ pOff d.val t.val)) ||
        elemOffTripleOk d.val t.val o.val = true := by decide

private lemma elemOffTriple_spec {d t o : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 3) (ht : t < d)
    (ho : o < 11) (hol : o ≠ lOff d t) (hop : o ≠ pOff d t) :
    let p := elemOffTriple d t o
    (o = p.1 ∨ o = p.2.1 ∨ o = p.2.2) ∧ p.1 < 11 ∧ p.2.1 < 11 ∧ p.2.2 < 11 ∧
    p.1 ≠ lOff d t ∧ p.1 ≠ pOff d t ∧ p.2.1 ≠ lOff d t ∧ p.2.1 ≠ pOff d t ∧
    p.2.2 ≠ lOff d t ∧ p.2.2 ≠ pOff d t ∧
    (elemIntDirBool d p.1 p.2.1 || elemIntDirBool d p.2.1 p.1) = true ∧
    (elemIntDirBool d p.2.1 p.2.2 || elemIntDirBool d p.2.2 p.2.1) = true ∧
    p.1 ≠ p.2.2 ∧
    elemOffTriple d t p.1 = p ∧ elemOffTriple d t p.2.1 = p ∧ elemOffTriple d t p.2.2 = p := by
  have h := elemOffTripleOk_eq_true ⟨d, by omega⟩ ⟨t, by omega⟩ ⟨o, ho⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', elemOffTripleOk, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simpa [and_assoc, or_assoc] using h.resolve_left (by simp [hd1, ht, hol, hop])

private def tripOffTriple (inC : Bool) (r : ℕ) : ℕ × ℕ × ℕ :=
  if inC then (4, 3, 5)
  else if r = 0 ∨ r = 1 ∨ r = 4 then (0, 4, 1) else (3, 5, 2)

private lemma tripOffTriple_spec :
    ∀ (inC : Bool) (r : Fin 6), (inC = true → 3 ≤ r.val) →
      let p := tripOffTriple inC r.val
      (r.val = p.1 ∨ r.val = p.2.1 ∨ r.val = p.2.2) ∧ p.1 < 6 ∧ p.2.1 < 6 ∧ p.2.2 < 6 ∧
      (inC = true → 3 ≤ p.1 ∧ 3 ≤ p.2.1 ∧ 3 ≤ p.2.2) ∧
      (tripIntDirBool p.1 p.2.1 || tripIntDirBool p.2.1 p.1) = true ∧
      (tripIntDirBool p.2.1 p.2.2 || tripIntDirBool p.2.2 p.2.1) = true ∧
      p.1 ≠ p.2.2 ∧
      tripOffTriple inC p.1 = p ∧ tripOffTriple inC p.2.1 = p ∧
      tripOffTriple inC p.2.2 = p := by decide

/-- Forward soundness: an exact cover of `I` yields a `coreTargetK I` packing in `coreGraph I`. -/
theorem coreGraph_pack_forward {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    (hcov_orig : I.HasExactCover) :
    coreTargetK I ≤ (coreGraph I).inducedP3PackingNum := by
  classical
  obtain ⟨C, hC_lt, hcov⟩ := (core_exactCover_iff hI).mp hcov_orig
  let ownerE (e : ℕ) : ℕ := if he : e < coreN I then Classical.choose (hcov e he) else 0
  have hownerE : ∀ {e}, e < coreN I →
      ownerE e < degE I e ∧ occJ I e (ownerE e) ∈ C ∧
      ∀ t, t < degE I e ∧ occJ I e t ∈ C → t = ownerE e := fun {e} he ↦ by
    dsimp only [ownerE]; simp only [he, ↓reduceDIte]
    exact ⟨(Classical.choose_spec (hcov e he)).1.1,
      (Classical.choose_spec (hcov e he)).1.2, (Classical.choose_spec (hcov e he)).2⟩
  let extE (j r : ℕ) : ℕ :=
    if h : j < coreM I ∧ r < 3 then Classical.choose (exists_occ_eq hI h.1 h.2) else 0
  let extT (j r : ℕ) : ℕ :=
    if h : j < coreM I ∧ r < 3 then
      Classical.choose (Classical.choose_spec (exists_occ_eq hI h.1 h.2)).2
    else 0
  have hext : ∀ {j r}, j < coreM I → r < 3 →
      extE j r < coreN I ∧ extT j r < degE I (extE j r) ∧
      occJ I (extE j r) (extT j r) = j ∧ occR I (extE j r) (extT j r) = r := fun hj hr ↦ by
    dsimp only [extE, extT]; simp only [hj, hr, and_self, ↓reduceDIte]
    have hs1 := Classical.choose_spec (exists_occ_eq hI hj hr)
    have hs2 := Classical.choose_spec hs1.2; exact ⟨hs1.1, hs2.1, hs2.2.1, hs2.2.2⟩
  have hext_owner : ∀ {j r}, j ∈ C → r < 3 → extT j r = ownerE (extE j r) := fun hj hr ↦ by
    have hs := hext (hC_lt _ hj) hr
    exact (hownerE hs.1).2.2 _ ⟨hs.2.1, by rw [hs.2.2.1]; exact hj⟩
  have hext_inv : ∀ {e}, e < coreN I →
      extE (occJ I e (ownerE e)) (occR I e (ownerE e)) = e := fun {e} he ↦ by
    have hoe := hownerE he; obtain ⟨hJ, hR⟩ := occJ_lt_and_occR_lt hI he hoe.1
    have hs := hext hJ hR; exact (occ_inj hI hs.1 he hs.2.1 hoe.1 hs.2.2.1 hs.2.2.2).1
  let nV := coreNumVerts I
  let tripleOf (v : ℕ) : ℕ × ℕ × ℕ :=
    let b := 6 * coreM I
    if v < b then
      let j := v / 6; let r := v % 6
      if j ∈ C ∧ r < 3 then
        let e := extE j r; (lVert I e (ownerE e), pVert I e (ownerE e), v)
      else
        let p := tripOffTriple (decide (j ∈ C)) r; (6 * j + p.1, 6 * j + p.2.1, 6 * j + p.2.2)
    else
      let e := (v - b) / 11; let B := b + 11 * e; let o := (v - b) % 11; let t := ownerE e
      if v = lVert I e t ∨ v = pVert I e t then (lVert I e t, pVert I e t, uVert I e t)
      else
        let p := elemOffTriple (degE I e) t o; (B + p.1, B + p.2.1, B + p.2.2)
  have hlt_nV_b : ∀ {x}, x < 6 * coreM I → x < nV := fun {x} hx ↦ by
    dsimp only [nV, coreNumVerts] at hx ⊢; omega
  have hlp_valid : ∀ {e}, e < coreN I →
      let t := (lVert I e (ownerE e), pVert I e (ownerE e), uVert I e (ownerE e))
      t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV ∧
      coreAdj I t.1 t.2.1 = true ∧ coreAdj I t.2.1 t.2.2 = true ∧ t.1 ≠ t.2.2 ∧
      tripleOf t.1 = t ∧ tripleOf t.2.1 = t ∧ tripleOf t.2.2 = t := fun {e} he ↦ by
    have hoe := hownerE he; obtain ⟨hJ, hR⟩ := occJ_lt_and_occR_lt hI he hoe.1
    have hd := degE_pos_le_three I e
    have hlo := off_bounds ⟨degE I e, by omega⟩ ⟨ownerE e, by omega⟩
    have hadj := lOff_pOff_adj ⟨degE I e, by omega⟩ ⟨ownerE e, by omega⟩ hd.1 hoe.1
    dsimp only at hlo hadj
    have hu_lt := uVert_lt hI he hoe.1
    have hdl := lVert_spec he hoe.1; have hdp := pVert_spec he hoe.1
    refine ⟨hdl.2.1, hdp.2.1, hlt_nV_b hu_lt, coreAdj_elemInt he hlo.1 hlo.2.1 hadj,
      coreAdj_elemExt he hoe.1, Nat.ne_of_gt (hu_lt.trans_le hdl.1), ?_, ?_, ?_⟩
    · dsimp only [tripleOf]
      simp only [show ¬ lVert I e (ownerE e) < 6 * coreM I by omega, ↓reduceIte, hdl.2.2.1, true_or]
    · dsimp only [tripleOf]
      simp only [show ¬ pVert I e (ownerE e) < 6 * coreM I by omega, ↓reduceIte, hdp.2.2.1, or_true]
    · dsimp only [tripleOf]
      simp only [hu_lt, ↓reduceIte, show uVert I e (ownerE e) / 6 = occJ I e (ownerE e) by
          dsimp [uVert]; omega,
        show uVert I e (ownerE e) % 6 = occR I e (ownerE e) by dsimp [uVert]; omega,
        hoe.2, hR, and_self, hext_inv he]
  have hvalid : ∀ v < nV,
      let t := tripleOf v
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) ∧ t.1 < nV ∧ t.2.1 < nV ∧ t.2.2 < nV ∧
      coreAdj I t.1 t.2.1 = true ∧ coreAdj I t.2.1 t.2.2 = true ∧ t.1 ≠ t.2.2 ∧
      tripleOf t.1 = t ∧ tripleOf t.2.1 = t ∧ tripleOf t.2.2 = t := by
    intro v hv
    by_cases hvb : v < 6 * coreM I
    · have hj : v / 6 < coreM I := by omega
      by_cases hjr : v / 6 ∈ C ∧ v % 6 < 3
      · have he := (hext hj hjr.2).1
        have hu_eq : uVert I (extE (v / 6) (v % 6)) (ownerE (extE (v / 6) (v % 6))) = v := by
          dsimp only [uVert]
          rw [← hext_owner hjr.1 hjr.2, (hext hj hjr.2).2.2.1, (hext hj hjr.2).2.2.2]; omega
        have htr : tripleOf v = (lVert I (extE (v / 6) (v % 6)) (ownerE (extE (v / 6) (v % 6))),
            pVert I (extE (v / 6) (v % 6)) (ownerE (extE (v / 6) (v % 6))), v) := by
          dsimp only [tripleOf]; simp only [hvb, hjr, and_self, ↓reduceIte]
        rw [htr]; have hlp := hlp_valid he; rw [hu_eq] at hlp
        exact ⟨Or.inr (Or.inr rfl), hlp⟩
      · have hcond : decide (v / 6 ∈ C) = true → 3 ≤ v % 6 := fun hc ↦
          not_lt.mp fun hr3 ↦ hjr ⟨decide_eq_true_eq.mp hc, hr3⟩
        obtain ⟨hvmem, h1, h2, h3, hinc, hadj1, hadj2, hne13, ht1, ht2, ht3⟩ :=
          tripOffTriple_spec (decide (v / 6 ∈ C)) ⟨v % 6, by omega⟩ hcond
        dsimp only at hvmem h1 h2 h3 hinc hadj1 hadj2 hne13 ht1 ht2 ht3
        have htr : tripleOf v = (6 * (v / 6) + (tripOffTriple (decide (v / 6 ∈ C)) (v % 6)).1,
            6 * (v / 6) + (tripOffTriple (decide (v / 6 ∈ C)) (v % 6)).2.1,
            6 * (v / 6) + (tripOffTriple (decide (v / 6 ∈ C)) (v % 6)).2.2) := by
          dsimp only [tripleOf]; simp only [hvb, hjr, ↓reduceIte]
        have hft : ∀ k, k < 6 → (decide (v / 6 ∈ C) = true → 3 ≤ k) →
            tripOffTriple (decide (v / 6 ∈ C)) k = tripOffTriple (decide (v / 6 ∈ C)) (v % 6) →
            tripleOf (6 * (v / 6) + k) =
              (6 * (v / 6) + (tripOffTriple (decide (v / 6 ∈ C)) (v % 6)).1,
               6 * (v / 6) + (tripOffTriple (decide (v / 6 ∈ C)) (v % 6)).2.1,
               6 * (v / 6) + (tripOffTriple (decide (v / 6 ∈ C)) (v % 6)).2.2) := by
          intro k hk hkc hpk
          have hno : ¬ (v / 6 ∈ C ∧ k < 3) := by
            rintro ⟨hc, hk3⟩; have := hkc (decide_eq_true hc); omega
          dsimp only [tripleOf]
          simp only [show 6 * (v / 6) + k < 6 * coreM I by omega, ↓reduceIte,
            show (6 * (v / 6) + k) / 6 = v / 6 by omega,
            show (6 * (v / 6) + k) % 6 = k by omega, hno, hpk]
        rw [htr]; refine ⟨?_, hlt_nV_b (by dsimp; omega), hlt_nV_b (by dsimp; omega),
          hlt_nV_b (by dsimp; omega), coreAdj_triple hj h1 h2 hadj1, coreAdj_triple hj h2 h3 hadj2,
          fun h ↦ hne13 (Nat.add_left_cancel h), hft _ h1 (fun hc ↦ (hinc hc).1) ht1,
          hft _ h2 (fun hc ↦ (hinc hc).2.1) ht2, hft _ h3 (fun hc ↦ (hinc hc).2.2) ht3⟩
        have hvdiv : v = 6 * (v / 6) + v % 6 := by omega
        rcases hvmem with h | h | h <;> [left; (right; left); (right; right)] <;>
          rw [← h] <;> exact hvdiv
    · have he : (v - 6 * coreM I) / 11 < coreN I := by dsimp [nV, coreNumVerts] at hv; omega
      have ht := (hownerE he).1; have hdeg := degE_pos_le_three I ((v - 6 * coreM I) / 11)
      by_cases hlpv : v = lVert I ((v - 6 * coreM I) / 11) (ownerE ((v - 6 * coreM I) / 11)) ∨
          v = pVert I ((v - 6 * coreM I) / 11) (ownerE ((v - 6 * coreM I) / 11))
      · have htr : tripleOf v =
            (lVert I ((v - 6 * coreM I) / 11) (ownerE ((v - 6 * coreM I) / 11)),
             pVert I ((v - 6 * coreM I) / 11) (ownerE ((v - 6 * coreM I) / 11)),
             uVert I ((v - 6 * coreM I) / 11) (ownerE ((v - 6 * coreM I) / 11))) := by
          dsimp only [tripleOf]; simp only [hvb, ↓reduceIte, hlpv]
        rw [htr]
        exact ⟨by rcases hlpv with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)],
          hlp_valid he⟩
      · have hol : (v - 6 * coreM I) % 11 ≠
            lOff (degE I ((v - 6 * coreM I) / 11)) (ownerE ((v - 6 * coreM I) / 11)) := fun h ↦
          hlpv (Or.inl (by dsimp only [lVert] at h ⊢; omega))
        have hop : (v - 6 * coreM I) % 11 ≠
            pOff (degE I ((v - 6 * coreM I) / 11)) (ownerE ((v - 6 * coreM I) / 11)) := fun h ↦
          hlpv (Or.inr (by dsimp only [pVert] at h ⊢; omega))
        obtain ⟨hvmem, h1, h2, h3, hn1l, hn1p, hn2l, hn2p, hn3l, hn3p,
          hadj1, hadj2, hne13, ht1, ht2, ht3⟩ :=
          elemOffTriple_spec hdeg.1 hdeg.2 ht (Nat.mod_lt _ (by decide)) hol hop
        let e := (v - 6 * coreM I) / 11; let B := 6 * coreM I + 11 * e
        let q := elemOffTriple (degE I e) (ownerE e) ((v - 6 * coreM I) % 11)
        have htr : tripleOf v = (B + q.1, B + q.2.1, B + q.2.2) := by
          dsimp only [tripleOf, q, B, e]; simp only [hvb, ↓reduceIte, hlpv]
        have hB_lt : ∀ k < 11, B + k < nV := fun k hk ↦ by dsimp [B, e, nV, coreNumVerts]; omega
        have hf : ∀ k, k < 11 → k ≠ lOff (degE I e) (ownerE e) →
            k ≠ pOff (degE I e) (ownerE e) → elemOffTriple (degE I e) (ownerE e) k = q →
            tripleOf (B + k) = (B + q.1, B + q.2.1, B + q.2.2) := fun k hk hkl hkp hpk ↦ by
          have hno : ¬ (B + k = lVert I e (ownerE e) ∨ B + k = pVert I e (ownerE e)) := by
            rintro (h | h) <;> [apply hkl; apply hkp] <;> dsimp [B, lVert, pVert] at h <;> omega
          dsimp only [tripleOf]
          simp only [show ¬ B + k < 6 * coreM I by dsimp [B]; omega, ↓reduceIte,
            show (B + k - 6 * coreM I) / 11 = e by dsimp [B]; omega,
            show (B + k - 6 * coreM I) % 11 = k by dsimp [B]; omega, hno, hpk]
          rfl
        rw [htr]; refine ⟨?_, hB_lt _ h1, hB_lt _ h2, hB_lt _ h3,
          coreAdj_elemInt he h1 h2 hadj1, coreAdj_elemInt he h2 h3 hadj2,
          fun h ↦ hne13 (Nat.add_left_cancel h), hf _ h1 hn1l hn1p ht1,
          hf _ h2 hn2l hn2p ht2, hf _ h3 hn3l hn3p ht3⟩
        have hvdiv : v = 6 * coreM I + 11 * e + (v - 6 * coreM I) % 11 := by
          dsimp only [e]; omega
        rcases hvmem with h | h | h <;> [left; (right; left); (right; right)] <;>
          dsimp only [B] <;> rw [← h] <;> exact hvdiv
  let mkV : Fin nV → Σ u w : Fin nV, (coreGraph I).Walk u w := fun v ↦
    mkCoreP3 hI (tripleOf v.val) (let h := hvalid v.val v.isLt; ⟨h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
  let ℱ := Finset.univ.image mkV
  have hmkV_eq : ∀ v w : Fin nV, w ∈ (mkV v).2.2.support → mkV w = mkV v := fun v w hw ↦ by
    have hv := hvalid v.val v.isLt; dsimp only [mkV, mkCoreP3] at hw
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hw
    apply mkCoreP3_congr
    rcases hw with h | h | h <;> rw [h]
    · exact hv.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.2
  have hℱ : (coreGraph I).IsInducedP3Packing (ℱ : Set _) := by
    rw [SimpleGraph.isInducedP3Packing_def]
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne w hw₁ hw₂ ↦ ?_⟩
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact mkCoreP3_induced hI _ _
    · obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      exact hne ((hmkV_eq v₁ w hw₁).symm.trans (hmkV_eq v₂ w hw₂))
  have hbi : ℱ.biUnion (fun p ↦ p.2.2.support.toFinset) = Finset.univ := by
    ext v; rw [Finset.mem_biUnion]; simp only [Finset.mem_univ, iff_true]
    refine ⟨mkV v, Finset.mem_image_of_mem _ (Finset.mem_univ _), List.mem_toFinset.mpr ?_⟩
    dsimp only [mkV, mkCoreP3]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    rcases (hvalid v.val v.isLt).1 with h | h | h <;> [left; (right; left); (right; right)] <;>
      exact Fin.ext h
  have hsum := sum_support_card_of_packing hℱ
  rw [hbi, Finset.card_univ, Fintype.card_fin] at hsum
  have h3k : 3 * coreTargetK I = nV := by
    obtain ⟨q, hq⟩ := three_dvd_coreN hI
    dsimp only [coreTargetK, nV, coreNumVerts]; rw [hq]
    simp [Nat.mul_div_right _ (by decide : 0 < 3)]; omega
  exact (show ℱ.card = coreTargetK I by omega) ▸ SimpleGraph.card_le_inducedP3PackingNum hℱ

private lemma block_filter_card {n b k m : ℕ} (hk : 0 < k) (hb : b + k * (m + 1) ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ b ≤ v.val ∧ (v.val - b) / k = m).card = k :=
  calc _ = (Finset.range k).card := Finset.card_bij (fun v _ ↦ (v.val - b) % k)
        (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hk))
        (fun v₁ hv₁ v₂ hv₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
          have d1 := Nat.div_add_mod (v₁.val - b) k; have d2 := Nat.div_add_mod (v₂.val - b) k
          rw [h1.2, heq] at d1; rw [h2.2] at d2; exact Fin.ext (by omega))
        (fun r hr ↦ let hr' := Finset.mem_range.mp hr
          ⟨⟨b + k * m + r, by rw [Nat.mul_add_one] at hb; omega⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by
             dsimp; have hsub : b + k * m + r - b = r + k * m := by omega
             rw [hsub, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr', zero_add]⟩,
           by dsimp; have hsub : b + k * m + r - b = r + k * m := by omega
              rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']⟩)
    _ = k := Finset.card_range k

private lemma lVert_unique_nbr {I : ExactThreeCoverInstance} (hI : CoreX3C I) {e t : ℕ}
    (he : e < coreN I) (ht : t < degE I e) {w : Fin (coreNumVerts I)}
    (hadj : (coreGraph I).Adj ⟨lVert I e t, (lVert_spec he ht).2.1⟩ w) :
    w.val = pVert I e t := by
  have hdm := lVert_spec he ht; have hdeg := degE_pos_le_three I e
  have hoc := off_color ⟨degE I e, by omega⟩ ⟨t, by omega⟩ hdeg.1 ht; dsimp only at hoc
  have hcol : isColor1 I (lVert I e t) = false := by
    simp [isColor1, show ¬ lVert I e t < 6 * coreM I by omega, hdm.2.2.1, hdm.2.2.2, hoc.1]
  have hdir : coreDirEdge I w.val (lVert I e t) = true := by
    rw [coreGraph_adj_iff hI, coreAdj, Bool.or_eq_true] at hadj
    exact hadj.resolve_left fun h ↦
      Bool.noConfusion ((coreDirEdge_color hI h).2.2.1.symm.trans hcol)
  simp only [coreDirEdge, Bool.or_eq_true] at hdir; rcases hdir with (htr | hi) | hext
  · exfalso; simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at htr; omega
  · simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with ⟨⟨⟨⟨⟨hbw, _⟩, _⟩, _⟩, hblk⟩, hc⟩
    rw [hdm.2.2.1] at hblk; rw [hblk, hdm.2.2.2] at hc
    have hk := elemIntDirBool_lOff ⟨degE I e, by omega⟩ ⟨t, by omega⟩
      ⟨(w.val - 6 * coreM I) % 11, Nat.mod_lt _ (by decide)⟩ hdeg.1 ht hc
    dsimp only at hk; dsimp only [pVert]; omega
  · exfalso; obtain ⟨_, _, _, _, hv, _⟩ := dirEdgeElemExt_spec hI hext
    dsimp [uVert] at hv; omega

private lemma pVert_nbrs {I : ExactThreeCoverInstance} (hI : CoreX3C I) {e t : ℕ}
    (he : e < coreN I) (ht : t < degE I e) {w : Fin (coreNumVerts I)}
    (hadj : (coreGraph I).Adj ⟨pVert I e t, (pVert_spec he ht).2.1⟩ w) :
    w.val = lVert I e t ∨ w.val = uVert I e t ∨ (2 ≤ degE I e ∧ w.val = xVert I e t) := by
  have hdm := pVert_spec he ht; have hdeg := degE_pos_le_three I e
  have hoc := off_color ⟨degE I e, by omega⟩ ⟨t, by omega⟩ hdeg.1 ht; dsimp only at hoc
  have hcol : isColor1 I (pVert I e t) = true := by
    simp [isColor1, show ¬ pVert I e t < 6 * coreM I by omega, hdm.2.2.1, hdm.2.2.2, hoc.2]
  have hdir : coreDirEdge I (pVert I e t) w.val = true := by
    rw [coreGraph_adj_iff hI, coreAdj, Bool.or_eq_true] at hadj
    exact hadj.elim id fun h ↦
      absurd ((coreDirEdge_color hI h).2.2.2.symm.trans hcol) Bool.noConfusion
  simp only [coreDirEdge, Bool.or_eq_true] at hdir; rcases hdir with (htr | hi) | hext
  · exfalso; simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at htr; omega
  · simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with ⟨⟨⟨⟨⟨_, _⟩, hbw⟩, _⟩, hblk⟩, hc⟩
    rw [hdm.2.2.1] at hc hblk; rw [hdm.2.2.2] at hc
    have hpc := elemIntDirBool_pOff ⟨degE I e, by omega⟩ ⟨t, by omega⟩
      ⟨(w.val - 6 * coreM I) % 11, Nat.mod_lt _ (by decide)⟩ hdeg.1 ht hc
    dsimp only at hpc
    rcases hpc with hk | ⟨hd2, hk⟩
    · exact Or.inl (by dsimp [lVert]; omega)
    · exact Or.inr (Or.inr ⟨hd2, by dsimp [xVert]; omega⟩)
  · obtain ⟨_, _, t', ht', hv, _, _, ho⟩ := dirEdgeElemExt_spec hI hext
    rw [hdm.2.2.1] at ht' hv ho; rw [hdm.2.2.2] at ho
    obtain rfl : t' = t := congrArg Fin.val (pOff_inj ⟨degE I e, by omega⟩
      ⟨t', by omega⟩ ⟨t, by omega⟩ ht' ht ho.symm)
    exact Or.inr (Or.inl hv)

private lemma elem_boundary {I : ExactThreeCoverInstance} (hI : CoreX3C I) {e : ℕ}
    (_he : e < coreN I) {x y : Fin (coreNumVerts I)}
    (hx : 6 * coreM I ≤ x.val ∧ (x.val - 6 * coreM I) / 11 = e)
    (hy : ¬ (6 * coreM I ≤ y.val ∧ (y.val - 6 * coreM I) / 11 = e))
    (hadj : (coreGraph I).Adj x y) :
    ∃ t < degE I e, x.val = pVert I e t ∧ y.val = uVert I e t := by
  rw [coreGraph_adj_iff hI, coreAdj, Bool.or_eq_true] at hadj
  rcases hadj with hdir | hdir <;> simp only [coreDirEdge, Bool.or_eq_true] at hdir
  · rcases hdir with (htr | hi) | hext
    · exfalso; simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at htr; omega
    · exfalso; simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi; omega
    · obtain ⟨_, _, t, ht, hv, _, _, ho⟩ := dirEdgeElemExt_spec hI hext
      rw [hx.2] at ht hv ho; exact ⟨t, ht, by dsimp [pVert]; omega, hv⟩
  · exfalso; rcases hdir with (htr | hi) | hext
    · simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at htr; omega
    · simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi; omega
    · obtain ⟨_, _, _, _, hv, _⟩ := dirEdgeElemExt_spec hI hext; dsimp [uVert] at hv; omega

private lemma triple_boundary {I : ExactThreeCoverInstance} (hI : CoreX3C I) {j : ℕ}
    (_hj : j < coreM I) {x y : Fin (coreNumVerts I)}
    (hx : x.val < 6 * coreM I ∧ x.val / 6 = j) (hy : ¬ (y.val < 6 * coreM I ∧ y.val / 6 = j))
    (hadj : (coreGraph I).Adj x y) :
    ∃ e < coreN I, ∃ t < degE I e, occJ I e t = j ∧ x.val = uVert I e t ∧ y.val = pVert I e t := by
  rw [coreGraph_adj_iff hI, coreAdj, Bool.or_eq_true] at hadj
  rcases hadj with hdir | hdir <;> simp only [coreDirEdge, Bool.or_eq_true] at hdir
  · exfalso; rcases hdir with (htr | hi) | hext
    · simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at htr; omega
    · simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi; omega
    · obtain ⟨_, _⟩ := dirEdgeElemExt_spec hI hext; omega
  · rcases hdir with (htr | hi) | hext
    · exfalso; simp only [dirEdgeTriple, Bool.and_eq_true, decide_eq_true_eq] at htr; omega
    · exfalso; simp only [dirEdgeElemInt, Bool.and_eq_true, decide_eq_true_eq] at hi; omega
    · obtain ⟨_, hy', t, ht, hx_eq, _, _, ho⟩ := dirEdgeElemExt_spec hI hext
      let e := (y.val - 6 * coreM I) / 11
      have he : e < coreN I := by dsimp only [e, coreNumVerts] at hy' ⊢; omega
      exact ⟨e, he, t, ht, by dsimp [e, uVert] at hx_eq ⊢; omega, hx_eq,
        by dsimp only [pVert, e]; omega⟩

private lemma p3_walk_destruct {V : Type*} {G : SimpleGraph V}
    {p : Σ u v : V, G.Walk u v} (hi : p.2.2.IsInducedPath) (hlen : p.2.2.length = 2) :
    ∃ (a c d : V) (_ : G.Adj a c) (_ : G.Adj c d),
      a ≠ c ∧ c ≠ d ∧ a ≠ d ∧ ¬ G.Adj a d ∧ p.2.2.support = [a, c, d] := by
  rcases p with ⟨_, _, q⟩; cases q with
  | nil => simp at hlen
  | cons hab q₁ => cases q₁ with
    | nil => simp at hlen
    | cons hbc q₂ => cases q₂ with
      | nil =>
        have hinc := (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff hab hbc).mp hi
        exact ⟨_, _, _, hab, hbc, hab.ne, hbc.ne, hinc.1, hinc.2, rfl⟩
      | cons => simp at hlen

private lemma boundary_sealing_dvd_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : G.IsInducedP3Packing (ℱ : Set _))
    (S : Finset V) (B : Finset (Σ u v : V, G.Walk u v)) (hB : B ⊆ ℱ)
    (owner : V → Σ u v : V, G.Walk u v)
    (hown : ∀ v, owner v ∈ ℱ ∧ v ∈ (owner v).2.2.support ∧
      ∀ p ∈ ℱ, v ∈ p.2.2.support → owner v = p)
    (hseal : ∀ p ∈ ℱ, ∀ x ∈ S, ∀ y ∉ S,
      x ∈ p.2.2.support → y ∈ p.2.2.support → G.Adj x y → p ∈ B) :
    3 ∣ (S.card - (S ∩ B.biUnion (fun p ↦ p.2.2.support.toFinset)).card) := by
  classical
  have hcross : ∀ p ∈ ℱ, p ∉ B → (∃ x ∈ S, x ∈ p.2.2.support) →
      p.2.2.support.toFinset ⊆ S := by
    intro p hp hpB ⟨x, hxS, hxp⟩
    have hspec := ((SimpleGraph.isInducedP3Packing_def _ _).mp hℱ).1 p hp
    obtain ⟨a, c, d, hac, hcd, _, _, _, _, hsupp⟩ := p3_walk_destruct hspec.1 hspec.2
    have ha_m : a ∈ p.2.2.support := hsupp ▸ by simp
    have hc_m : c ∈ p.2.2.support := hsupp ▸ by simp
    have hd_m : d ∈ p.2.2.support := hsupp ▸ by simp
    have hcS : c ∈ S := by
      by_contra hnc; rw [hsupp, List.mem_cons, List.mem_cons, List.mem_singleton] at hxp
      rcases hxp with rfl | rfl | rfl
      · exact hpB (hseal p hp _ hxS c hnc ha_m hc_m hac)
      · exact hnc hxS
      · exact hpB (hseal p hp _ hxS c hnc hd_m hc_m hcd.symm)
    have haS : a ∈ S := by
      by_contra hna; exact hpB (hseal p hp c hcS a hna hc_m ha_m hac.symm)
    have hdS : d ∈ S := by
      by_contra hnd; exact hpB (hseal p hp c hcS d hnd hc_m hd_m hcd)
    intro z hz
    rw [List.mem_toFinset, hsupp, List.mem_cons, List.mem_cons, List.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  let ℱ_in := ℱ.filter fun p ↦ p ∉ B ∧ p.2.2.support.toFinset ⊆ S
  have heq : S \ B.biUnion (fun p ↦ p.2.2.support.toFinset) =
      ℱ_in.biUnion (fun p ↦ p.2.2.support.toFinset) := by
    ext z; simp only [ℱ_in, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
      List.mem_toFinset, not_exists, not_and]
    exact ⟨fun ⟨hzS, hzB⟩ ↦ ⟨owner z, ⟨(hown z).1, fun hB' ↦ hzB (owner z) hB' (hown z).2.1,
        hcross (owner z) (hown z).1 (fun hB' ↦ hzB (owner z) hB' (hown z).2.1)
          ⟨z, hzS, (hown z).2.1⟩⟩, (hown z).2.1⟩,
      fun ⟨p, ⟨hpℱ, hpB, hpS⟩, hzp⟩ ↦ ⟨hpS (List.mem_toFinset.mpr hzp),
        fun q hqB hzq ↦ hpB ((hown z).2.2 p hpℱ hzp ▸ ((hown z).2.2 q (hB hqB) hzq).symm ▸ hqB)⟩⟩
  have hℱ_in : G.IsInducedP3Packing (ℱ_in : Set _) :=
    hℱ.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hcard : (S \ B.biUnion (fun p ↦ p.2.2.support.toFinset)).card = 3 * ℱ_in.card := by
    rw [heq]; exact sum_support_card_of_packing hℱ_in
  have hs := Finset.card_sdiff_add_card_inter S (B.biUnion fun p ↦ p.2.2.support.toFinset)
  exact ⟨ℱ_in.card, by omega⟩

/-- Backward soundness: a `coreTargetK I` packing in `coreGraph I` yields an exact cover of `I`. -/
theorem coreGraph_pack_backward {I : ExactThreeCoverInstance} (hI : CoreX3C I)
    (hpack : coreTargetK I ≤ (coreGraph I).inducedP3PackingNum) :
    I.HasExactCover := by
  classical
  obtain ⟨ℱ, hcard, hℱ⟩ := (mem_inducedP3PackingLanguage_iff_exists_finset
    (⟨coreNumVerts I, coreGraph I⟩, coreTargetK I)).mp
    (mem_inducedP3PackingLanguage_iff.mpr hpack)
  let G := coreGraph I; let nV := coreNumVerts I
  have h3k : 3 * coreTargetK I = nV := by
    obtain ⟨q, hq⟩ := three_dvd_coreN hI
    dsimp only [coreTargetK, nV, coreNumVerts]; rw [hq]
    simp [Nat.mul_div_right _ (by decide : 0 < 3)]; omega
  have hbi : ℱ.biUnion (fun p ↦ p.2.2.support.toFinset) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [sum_support_card_of_packing hℱ, hcard, h3k, Fintype.card_fin]
  have hex_own : ∀ v : Fin nV, ∃ p ∈ ℱ, v ∈ p.2.2.support := fun v ↦ by
    have hmem : v ∈ ℱ.biUnion (fun p ↦ p.2.2.support.toFinset) := hbi ▸ Finset.mem_univ v
    simpa using hmem
  let owner (v : Fin nV) : Σ u w : Fin nV, G.Walk u w := Classical.choose (hex_own v)
  have hown : ∀ v : Fin nV, owner v ∈ ℱ ∧ v ∈ (owner v).2.2.support ∧
      ∀ p ∈ ℱ, v ∈ p.2.2.support → owner v = p := fun v ↦
    ⟨(Classical.choose_spec (hex_own v)).1, (Classical.choose_spec (hex_own v)).2,
      fun p hp hvp ↦ by_contra fun hne ↦ ((SimpleGraph.isInducedP3Packing_def _ _).mp hℱ).2
        (Classical.choose_spec (hex_own v)).1 hp hne v (Classical.choose_spec (hex_own v)).2 hvp⟩
  have hp3_nbr : ∀ {v c₀ : Fin nV}, (∀ z, G.Adj v z → z = c₀) →
      owner c₀ = owner v ∧ ∃ z, G.Adj c₀ z ∧ z ≠ v ∧
        (owner v).2.2.support.toFinset = {v, c₀, z} := fun {v c₀} huniq ↦ by
    have ho := ((SimpleGraph.isInducedP3Packing_def _ _).mp hℱ).1 (owner v) (hown v).1
    obtain ⟨a, c, d, hac, hcd, _, _, had', _, hsupp⟩ := p3_walk_destruct ho.1 ho.2
    have hvm : v ∈ (owner v).2.2.support := (hown v).2.1
    rw [hsupp, List.mem_cons, List.mem_cons, List.mem_singleton] at hvm
    rcases hvm with hva | hvc | hvd
    · obtain rfl : c = c₀ := huniq c (hva ▸ hac)
      refine ⟨(hown c).2.2 (owner v) (hown v).1 (hsupp ▸ by simp), d, hcd,
        fun hd ↦ had' (hva.symm.trans hd.symm), ?_⟩
      ext z; simp only [List.mem_toFinset, hsupp, hva, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
    · exact absurd ((huniq a (hvc ▸ hac.symm)).trans (huniq d (hvc ▸ hcd)).symm) had'
    · obtain rfl : c = c₀ := huniq c (hvd ▸ hcd.symm)
      refine ⟨(hown c).2.2 (owner v) (hown v).1 (hsupp ▸ by simp), a, hac.symm,
        fun ha ↦ had' (ha.trans hvd), ?_⟩
      ext z; simp only [List.mem_toFinset, hsupp, hvd, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]; tauto
  let lFin (e t : ℕ) (he : e < coreN I) (ht : t < degE I e) : Fin nV :=
    ⟨lVert I e t, (lVert_spec he ht).2.1⟩
  let pFin (e t : ℕ) (he : e < coreN I) (ht : t < degE I e) : Fin nV :=
    ⟨pVert I e t, (pVert_spec he ht).2.1⟩
  let xFin (e t : ℕ) (he : e < coreN I) (ht : t < degE I e) : Fin nV :=
    ⟨xVert I e t, (xVert_spec he ht).2.1⟩
  let uFin (e t : ℕ) (he : e < coreN I) (ht : t < degE I e) : Fin nV :=
    ⟨uVert I e t, (uVert_lt hI he ht).trans_le (by dsimp [nV, coreNumVerts]; omega)⟩
  have hL_pull : ∀ e (he : e < coreN I) t (ht : t < degE I e),
      owner (pFin e t he ht) = owner (lFin e t he ht) ∧
      ((uFin e t he ht ∈ (owner (lFin e t he ht)).2.2.support ∧
        (owner (lFin e t he ht)).2.2.support.toFinset =
          {lFin e t he ht, pFin e t he ht, uFin e t he ht}) ∨
       (2 ≤ degE I e ∧ xFin e t he ht ∈ (owner (lFin e t he ht)).2.2.support ∧
        (owner (lFin e t he ht)).2.2.support.toFinset =
          {lFin e t he ht, pFin e t he ht, xFin e t he ht})) := fun e he t ht ↦ by
    obtain ⟨hoc, z, hzp, hzne, hfin⟩ :=
      hp3_nbr (c₀ := pFin e t he ht) fun z hz ↦ Fin.ext (lVert_unique_nbr hI he ht hz)
    have hzm : z ∈ (owner (lFin e t he ht)).2.2.support := by rw [← List.mem_toFinset, hfin]; simp
    rcases pVert_nbrs hI he ht hzp with h1 | h2 | ⟨hd2, h3⟩
    · exact absurd (Fin.ext h1) hzne
    · obtain rfl : z = uFin e t he ht := Fin.ext h2; exact ⟨hoc, Or.inl ⟨hzm, hfin⟩⟩
    · obtain rfl : z = xFin e t he ht := Fin.ext h3; exact ⟨hoc, Or.inr ⟨hd2, hzm, hfin⟩⟩
  have hpull_fin : ∀ {e} (he : e < coreN I) {t} (ht : t < degE I e),
      uFin e t he ht ∈ (owner (lFin e t he ht)).2.2.support →
      (owner (lFin e t he ht)).2.2.support.toFinset =
        {lFin e t he ht, pFin e t he ht, uFin e t he ht} := fun {e} he {t} ht hum ↦ by
    rcases (hL_pull e he t ht).2 with ⟨_, hfin⟩ | ⟨_, _, hfin⟩; · exact hfin
    have hm : uFin e t he ht ∈
        ({lFin e t he ht, pFin e t he ht, xFin e t he ht} : Finset (Fin nV)) := by
      rw [← hfin, List.mem_toFinset]; exact hum
    have := uVert_lt hI he ht; have := (lVert_spec he ht).1
    have := (pVert_spec he ht).1; have := (xVert_spec he ht).1
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, uFin, lFin, pFin,
      xFin] at hm; omega
  have hL_inj : ∀ {e} (he : e < coreN I) {t₁ t₂} (ht₁ : t₁ < degE I e) (ht₂ : t₂ < degE I e),
      owner (lFin e t₁ he ht₁) = owner (lFin e t₂ he ht₂) → t₁ = t₂ :=
    fun {e} he {t₁ t₂} ht₁ ht₂ heq ↦ by
      by_contra hne
      have hm : lFin e t₁ he ht₁ ∈ (owner (lFin e t₂ he ht₂)).2.2.support := heq ▸ (hown _).2.1
      rw [← List.mem_toFinset] at hm; have hd := degE_pos_le_three I e
      have hneO := lOff_ne_other ⟨degE I e, by omega⟩ ⟨t₁, by omega⟩ ⟨t₂, by omega⟩
        ht₁ ht₂ (fun h ↦ hne (congrArg Fin.val h))
      dsimp only at hneO
      have hv_eq : ∀ o, lVert I e t₁ = 6 * coreM I + 11 * e + o → lOff (degE I e) t₁ ≠ o →
          False := fun o h hno ↦ by dsimp [lVert] at h; omega
      rcases (hL_pull e he t₂ ht₂).2 with ⟨_, hfin⟩ | ⟨_, _, hfin⟩ <;>
        rw [hfin, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm <;>
        rcases hm with h' | h' | h'
      · exact hv_eq _ (congrArg Fin.val h') hneO.1
      · exact hv_eq _ (congrArg Fin.val h') hneO.2.1
      · have := uVert_lt hI he ht₂; have := (lVert_spec he ht₁).1
        have hv := congrArg Fin.val h'; dsimp [lFin, uFin] at hv; omega
      · exact hv_eq _ (congrArg Fin.val h') hneO.1
      · exact hv_eq _ (congrArg Fin.val h') hneO.2.1
      · exact hv_eq _ (congrArg Fin.val h') hneO.2.2
  have hex_unique_pull : ∀ e (he : e < coreN I),
      ∃! t : Fin (degE I e), uFin e t.val he t.isLt ∈ (owner
          (lFin e t.val he t.isLt)).2.2.support := by
    intro e he
    let S_E : Finset (Fin nV) :=
      Finset.univ.filter fun v ↦ 6 * coreM I ≤ v.val ∧ (v.val - 6 * coreM I) / 11 = e
    have hSE_card : S_E.card = 11 :=
      block_filter_card (by decide) (by dsimp [nV, coreNumVerts]; omega)
    let B_E : Finset (Σ u w : Fin nV, G.Walk u w) :=
      (Finset.univ : Finset (Fin (degE I e))).image fun t ↦ owner (lFin e t.val he t.isLt)
    have hdvd := boundary_sealing_dvd_three hℱ S_E B_E
      (Finset.image_subset_iff.mpr fun t _ ↦ (hown _).1) owner hown
      (fun p hp x hx y hy hxp _ hadj ↦ by
        obtain ⟨t, ht, hxp_eq, _⟩ := elem_boundary hI he (Finset.mem_filter.mp hx).2
          (fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hadj
        have heq_o : p = owner (lFin e t he ht) := ((hown x).2.2 p hp hxp).symm.trans
          (by rw [show x = pFin e t he ht from Fin.ext hxp_eq, (hL_pull e he t ht).1])
        exact heq_o ▸ Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩)
    let pulls (t : Fin (degE I e)) :=
      uFin e t.val he t.isLt ∈ (owner (lFin e t.val he t.isLt)).2.2.support
    let PullE := (Finset.univ : Finset (Fin (degE I e))).filter pulls
    let part (t : Fin (degE I e)) := S_E ∩ (owner (lFin e t.val he t.isLt)).2.2.support.toFinset
    have hinter_eq : S_E ∩ B_E.biUnion (fun p ↦ p.2.2.support.toFinset) =
        Finset.univ.biUnion part := by ext z; simp [B_E, part]
    have hpart_disj : ((Finset.univ : Finset (Fin (degE I e))) : Set _).PairwiseDisjoint part :=
      fun t₁ _ t₂ _ hne ↦ by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
        rw [Finset.mem_inter, List.mem_toFinset] at hw₁ hw₂
        exact ((SimpleGraph.isInducedP3Packing_def _ _).mp hℱ).2 (hown _).1 (hown _).1
          (fun heq ↦ hne (Fin.ext (hL_inj he t₁.isLt t₂.isLt heq))) w hw₁.2 hw₂.2
    have hpart_card : ∀ t : Fin (degE I e), (part t).card = if pulls t then 2 else 3 := fun t ↦ by
      have hd := degE_pos_le_three I e
      have hdl : lFin e t.val he t.isLt ∈ S_E := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (lVert_spec he t.isLt).1, (lVert_spec he t.isLt).2.2.1⟩
      have hdp : pFin e t.val he t.isLt ∈ S_E := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (pVert_spec he t.isLt).1, (pVert_spec he t.isLt).2.2.1⟩
      have hdx : xFin e t.val he t.isLt ∈ S_E := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (xVert_spec he t.isLt).1, (xVert_spec he t.isLt).2.2.1⟩
      have huS : uFin e t.val he t.isLt ∉ S_E := fun h ↦ by
        have hmem := (Finset.mem_filter.mp h).2.1; have hult := uVert_lt hI he t.isLt
        simp only [uFin] at hmem; omega
      by_cases hpul : pulls t
      · simp only [hpul, ↓reduceIte]
        have heq : part t = {lFin e t.val he t.isLt, pFin e t.val he t.isLt} := by
          dsimp only [part]; rw [hpull_fin he t.isLt hpul]; ext z
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hzS, h⟩ ↦ h.elim Or.inl
              (fun h' ↦ h'.elim Or.inr fun hu ↦ absurd (hu ▸ hzS) huS),
            fun h ↦ ⟨h.elim (· ▸ hdl) (· ▸ hdp), h.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
        have hdist := (off_distinct ⟨degE I e, by omega⟩ ⟨t.val, by omega⟩).1
        dsimp only at hdist
        rw [heq, Finset.card_pair fun h ↦ hdist (by
          have := congrArg Fin.val h; dsimp [lFin, pFin, lVert, pVert] at this; omega)]
      · simp only [hpul, ↓reduceIte]
        have hfin : (owner (lFin e t.val he t.isLt)).2.2.support.toFinset =
            {lFin e t.val he t.isLt, pFin e t.val he t.isLt, xFin e t.val he t.isLt} :=
          (hL_pull e he t.val t.isLt).2.elim (fun h ↦ absurd h.1 hpul) fun h ↦ h.2.2
        have heq : part t = (owner (lFin e t.val he t.isLt)).2.2.support.toFinset := by
          refine Finset.inter_eq_right.mpr ?_
          rw [hfin]; intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have ho := ((SimpleGraph.isInducedP3Packing_def _ _).mp hℱ).1 _
          (hown (lFin e t.val he t.isLt)).1
        rw [heq, List.toFinset_card_of_nodup ho.1.isPath.support_nodup,
          SimpleGraph.Walk.length_support, ho.2]
    let interE := S_E ∩ B_E.biUnion (fun p ↦ p.2.2.support.toFinset)
    have hsum_eq : interE.card + PullE.card = 3 * degE I e := by
      dsimp only [interE]; rw [hinter_eq, Finset.card_biUnion hpart_disj]
      rw [show PullE.card = ∑ t : Fin (degE I e), if pulls t then 1 else 0 from
        Finset.card_filter _ _, ← Finset.sum_add_distrib]
      have h3 : ∀ t ∈ (Finset.univ : Finset (Fin (degE I e))),
          (part t).card + (if pulls t then 1 else 0) = 3 := fun t _ ↦ by
        rw [hpart_card t]; split_ifs <;> omega
      rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    have hP_le : PullE.card ≤ degE I e :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hinter_le11 : interE.card ≤ 11 := hSE_card ▸ Finset.card_le_card Finset.inter_subset_left
    have hdeg := degE_pos_le_three I e
    have hdvd' : 3 ∣ (11 - interE.card) := by rw [← hSE_card]; convert hdvd
    obtain ⟨q, hq⟩ := hdvd'; have hP1 : PullE.card = 1 := by omega
    obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hP1
    have ht₀_mem : t₀ ∈ PullE := ht₀.symm ▸ Finset.mem_singleton_self t₀
    exact ⟨t₀, (Finset.mem_filter.mp ht₀_mem).2, fun t ht ↦
      Finset.mem_singleton.mp (ht₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
  let pullE (e : ℕ) (he : e < coreN I) := Classical.choose (hex_unique_pull e he)
  have hpullE : ∀ {e} (he : e < coreN I),
      uFin e (pullE e he).val he (pullE e he).isLt ∈
        (owner (lFin e (pullE e he).val he (pullE e he).isLt)).2.2.support ∧
      ∀ t : Fin (degE I e), uFin e t.val he t.isLt ∈ (owner (lFin e t.val he t.isLt)).2.2.support →
        t = pullE e he := fun he ↦ Classical.choose_spec (hex_unique_pull _ he)
  let C : Finset ℕ := (Finset.range (coreM I)).filter fun j ↦
    ∃ e : Fin (coreN I), occJ I e.val (pullE e.val e.isLt).val = j
  refine (core_exactCover_iff hI).mpr
    ⟨C, fun j hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1,
      fun e he ↦ ⟨(pullE e he).val, ⟨(pullE e he).isLt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (occJ_lt_and_occR_lt hI he (pullE e he).isLt).1, ⟨⟨e, he⟩, rfl⟩⟩⟩, fun t' ⟨ht', ht'C⟩ ↦ ?_⟩⟩
  let j := occJ I e t'; have hj : j < coreM I := (occJ_lt_and_occR_lt hI he ht').1
  obtain ⟨e₀, he₀_eq⟩ := (Finset.mem_filter.mp ht'C).2
  let S_j : Finset (Fin nV) := Finset.univ.filter fun v ↦ v.val < 6 * coreM I ∧ v.val / 6 = j
  have hSj_card : S_j.card = 6 := by
    have heq : S_j = Finset.univ.filter fun v : Fin nV ↦ 0 ≤ v.val ∧ (v.val - 0) / 6 = j := by
      ext v; simp [S_j]; omega
    rw [heq]; exact block_filter_card (by decide) (by dsimp [nV, coreNumVerts]; omega)
  let B_j : Finset (Σ u w : Fin nV, G.Walk u w) :=
    ℱ.filter fun p ↦ ∃ e₁ : Fin (coreN I), occJ I e₁.val (pullE e₁.val e₁.isLt).val = j ∧
      p = owner (lFin e₁.val (pullE e₁.val e₁.isLt).val e₁.isLt (pullE e₁.val e₁.isLt).isLt)
  have hdvd := boundary_sealing_dvd_three hℱ S_j B_j (Finset.filter_subset _ _) owner hown
    (fun p hp x hx y hy hxp hyp hadj ↦ by
      obtain ⟨e₁, he₁, t₁, ht₁, hJ₁, hxu, hypv⟩ := triple_boundary hI hj
        (Finset.mem_filter.mp hx).2
        (fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hadj
      have hpeq : p = owner (lFin e₁ t₁ he₁ ht₁) := by
        rw [← (hown y).2.2 p hp hyp, show y = pFin e₁ t₁ he₁ ht₁ from Fin.ext hypv,
          (hL_pull e₁ he₁ t₁ ht₁).1]
      have ht₁_val : t₁ = (pullE e₁ he₁).val := congrArg Fin.val ((hpullE he₁).2 ⟨t₁, ht₁⟩
        (by rw [← hpeq, show uFin e₁ t₁ he₁ ht₁ = x from Fin.ext hxu.symm]; exact hxp))
      refine Finset.mem_filter.mpr ⟨hp, ⟨e₁, he₁⟩, ht₁_val ▸ hJ₁, ?_⟩
      rw [hpeq]; congr 1; exact Fin.ext (by dsimp [lFin]; rw [ht₁_val]))
  let U_j : Finset (Fin nV) :=
    (Finset.univ : Finset (Fin 3)).image fun r ↦ ⟨6 * j + r.val, by dsimp [nV, coreNumVerts]; omega⟩
  let inter_j := S_j ∩ B_j.biUnion (fun p ↦ p.2.2.support.toFinset)
  have hsubU : inter_j ⊆ U_j := fun z hz ↦ by
    obtain ⟨hzS, hzB⟩ := Finset.mem_inter.mp hz
    have hzlt : z.val < 6 * coreM I := (Finset.mem_filter.mp hzS).2.1
    obtain ⟨p, hpB, hzp⟩ := Finset.mem_biUnion.mp hzB
    obtain ⟨_, e₁, hJ₁, rfl⟩ := Finset.mem_filter.mp hpB
    rw [hpull_fin e₁.isLt (pullE e₁.val e₁.isLt).isLt (hpullE e₁.isLt).1, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton] at hzp
    have hl := (lVert_spec e₁.isLt (pullE e₁.val e₁.isLt).isLt).1
    have hp := (pVert_spec e₁.isLt (pullE e₁.val e₁.isLt).isLt).1
    rcases hzp with h | h | h
    · exact absurd hzlt (by have := congrArg Fin.val h; dsimp [lFin] at this; omega)
    · exact absurd hzlt (by have := congrArg Fin.val h; dsimp [pFin] at this; omega)
    · refine Finset.mem_image.mpr ⟨⟨occR I e₁.val (pullE e₁.val e₁.isLt).val,
        (occJ_lt_and_occR_lt hI e₁.isLt
            (pullE e₁.val e₁.isLt).isLt).2⟩, Finset.mem_univ _, Fin.ext (by
          have hv := congrArg Fin.val h
          dsimp [uFin, uVert] at hv ⊢; rw [hJ₁] at hv; exact hv.symm)⟩
  have hne_inter : inter_j.Nonempty := by
    let t₀ := pullE e₀.val e₀.isLt
    have hu0 : uVert I e₀.val t₀.val < 6 * coreM I ∧ uVert I e₀.val t₀.val / 6 = j := by
      have := (occJ_lt_and_occR_lt hI e₀.isLt t₀.isLt).2
      have hlu := uVert_lt hI e₀.isLt t₀.isLt
      dsimp only [uVert, t₀] at *; rw [he₀_eq] at hlu ⊢; exact ⟨hlu, by omega⟩
    exact ⟨uFin e₀.val t₀.val e₀.isLt t₀.isLt, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩,
       Finset.mem_biUnion.mpr ⟨owner (lFin e₀.val t₀.val e₀.isLt t₀.isLt),
         Finset.mem_filter.mpr ⟨(hown _).1, e₀, he₀_eq, rfl⟩,
         List.mem_toFinset.mpr (hpullE e₀.isLt).1⟩⟩⟩
  have hU_card : U_j.card ≤ 3 :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hinter_pos : 0 < inter_j.card := Finset.card_pos.mpr hne_inter
  have hinter_le : inter_j.card ≤ 3 := (Finset.card_le_card hsubU).trans hU_card
  obtain ⟨q, hq⟩ : 3 ∣ (6 - inter_j.card) := by rw [← hSj_card]; convert hdvd
  have heqU : inter_j = U_j := Finset.eq_of_subset_of_card_le hsubU (by omega)
  have hu_mem : uFin e t' he ht' ∈ U_j := Finset.mem_image.mpr
    ⟨⟨occR I e t', (occJ_lt_and_occR_lt hI he ht').2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← heqU, Finset.mem_inter, Finset.mem_biUnion] at hu_mem
  obtain ⟨p, hpB, hup⟩ := hu_mem.2; obtain ⟨_, e₁, hJ₁, rfl⟩ := Finset.mem_filter.mp hpB
  rw [hpull_fin e₁.isLt (pullE e₁.val e₁.isLt).isLt (hpullE e₁.isLt).1, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at hup
  have hu_lt := uVert_lt hI he ht'
  have hl_ge := (lVert_spec e₁.isLt (pullE e₁.val e₁.isLt).isLt).1
  have hp_ge := (pVert_spec e₁.isLt (pullE e₁.val e₁.isLt).isLt).1
  rcases hup with h | h | h
  · exfalso; have hv := congrArg Fin.val h; dsimp [uFin, lFin] at hv; omega
  · exfalso; have hv := congrArg Fin.val h; dsimp [uFin, pFin] at hv; omega
  · have hv := congrArg Fin.val h; dsimp [uFin, uVert] at hv; dsimp only [j] at hJ₁
    have hR₁ := (occJ_lt_and_occR_lt hI he ht').2
    have hR₂ := (occJ_lt_and_occR_lt hI e₁.isLt (pullE e₁.val e₁.isLt).isLt).2
    obtain ⟨he_eq, ht_eq⟩ :=
        occ_inj hI he e₁.isLt ht' (pullE e₁.val e₁.isLt).isLt (by omega) (by omega)
    subst he_eq; exact ht_eq


/-! ### Polynomial-Time Encoding of `coreGraph` -/

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_eq_range (n : ℕ) (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v (hu : u < n) (hv : v < n), G.Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔ adj u v = true) :
    SimpleGraph.encodeFinGraph ⟨n, G⟩ =
      (List.range (n * n)).map fun idx ↦ adj (idx / n) (idx % n) := by
  classical
  refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at h₁
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h₁
  have hu : idx / n < n := Nat.div_lt_of_lt_mul h₁
  have hv : idx % n < n := Nat.mod_lt idx hn
  have hidx : (idx / n) * n + idx % n = idx := by rw [mul_comm]; exact Nat.div_add_mod idx n
  have hget' : (SimpleGraph.encodeFinGraph ⟨n, G⟩)[(idx / n) * n + idx % n]? =
      some (let _ := Classical.decRel G.Adj; decide (G.Adj ⟨idx / n, hu⟩ ⟨idx % n, hv⟩)) := by
    rw [SimpleGraph.encodeFinGraph_def,
      getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ (idx / n) (idx % n) hv]
    simp [hu, hv]
  have hget : (SimpleGraph.encodeFinGraph ⟨n, G⟩)[idx]? =
      some (let _ := Classical.decRel G.Adj; decide (G.Adj ⟨idx / n, hu⟩ ⟨idx % n, hv⟩)) :=
    (congrArg (fun k ↦ (SimpleGraph.encodeFinGraph ⟨n, G⟩)[k]?) hidx.symm).trans hget'
  have hl : (SimpleGraph.encodeFinGraph ⟨n, G⟩)[idx] =
      (let _ := Classical.decRel G.Adj; decide (G.Adj ⟨idx / n, hu⟩ ⟨idx % n, hv⟩)) :=
    Option.some.inj
      (List.getElem?_eq_getElem (by rw [SimpleGraph.length_encodeFinGraph]; exact h₁) ▸ hget)
  rw [hl, List.getElem_map, List.getElem_range]
  exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hadj (idx / n) (idx % n) hu hv)

section GadgetPoly
variable {α αΓ : Type} {ea : α → List αΓ} {fI : α → ExactThreeCoverInstance}

private lemma c_coreDirEdge [Finite αΓ] (hI : ComputableInPolyTime ea encodeExactThreeCover fI)
    {fu fv : α → ℕ} (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ coreDirEdge (fI x) (fu x) (fv x)) := by
  let hb := pmul (pconst 6) (computableInPolyTime_coreM hI)
  let hnV := padd hb (pmul (pconst 11) (computableInPolyTime_coreN hI))
  let htr := (((plt hu hb).and (plt hv hb)).and (peq (pdiv hu (pconst 6)) (pdiv hv (pconst 6)))).and
    (((peq (pmod hu (pconst 6)) (pconst 4)).and
        (((peq (pmod hv (pconst 6)) (pconst 0)).or (peq (pmod hv (pconst 6)) (pconst 1))).or
          (peq (pmod hv (pconst 6)) (pconst 3)))).or
      ((peq (pmod hu (pconst 6)) (pconst 5)).and
        ((peq (pmod hv (pconst 6)) (pconst 2)).or (peq (pmod hv (pconst 6)) (pconst 3)))))
  let he := pdiv (psub hu hb) (pconst 11); let hd := computableInPolyTime_degE hI he
  let hou := pmod (psub hu hb) (pconst 11); let hov := pmod (psub hv hb) (pconst 11)
  let h3a := (peq hou (pconst 6)).and ((peq hov (pconst 0)).or (peq hov (pconst 3)))
  let h3b := (peq hou (pconst 7)).and ((peq hov (pconst 1)).or (peq hov (pconst 4)))
  let h3c := (peq hou (pconst 8)).and ((peq hov (pconst 2)).or (peq hov (pconst 5)))
  let h3d := ((peq hou (pconst 9)).or (peq hou (pconst 10))).and
    (((peq hov (pconst 3)).or (peq hov (pconst 4))).or (peq hov (pconst 5)))
  let h2a := (peq hou (pconst 1)).and
    ((peq hov (pconst 0)).or ((peq hd (pconst 2)).and (peq hov (pconst 2))))
  let h2b := (peq hou (pconst 3)).and ((peq hov (pconst 2)).or (peq hov (pconst 4)))
  let h2c := (peq hou (pconst 6)).and ((peq hov (pconst 5)).or (peq hov (pconst 7)))
  let h2d := (peq hou (pconst 9)).and ((peq hov (pconst 8)).or (peq hov (pconst 10)))
  let hint := (((((ple hb hu).and (plt hu hnV)).and (ple hb hv)).and (plt hv hnV)).and
    (peq he (pdiv (psub hv hb) (pconst 11)))).and (ComputableInPolyTime.ite (peq hd (pconst 3))
      (((h3a.or h3b).or h3c).or h3d) (((h2a.or h2b).or h2c).or h2d))
  let hocc (k : ℕ) :=
    padd (pmul (pconst 6) (computableInPolyTime_occJ hI he (pconst k)))
      (computableInPolyTime_occR hI he (pconst k))
  let hext := ((ple hb hu).and (plt hu hnV)).and (ComputableInPolyTime.ite (peq hd (pconst 3))
    ((((peq hou (pconst 6)).and (peq hv (hocc 0))).or
      ((peq hou (pconst 7)).and (peq hv (hocc 1)))).or
      ((peq hou (pconst 8)).and (peq hv (hocc 2))))
    (((peq hou (pconst 1)).and (peq hv (hocc 0))).or
      (((peq hd (pconst 2)).and (peq hou (pconst 3))).and (peq hv (hocc 1)))))
  exact ((htr.or hint).or hext).of_eq fun x ↦ by
    dsimp only [coreDirEdge, dirEdgeTriple, dirEdgeElemInt, dirEdgeElemExt,
      tripIntDirBool, elemIntDirBool, coreNumVerts]
    by_cases h3 : degE (fI x) ((fu x - 6 * coreM (fI x)) / 11) = 3 <;>
      simp only [h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

end GadgetPoly

/-- `coreNumVerts` is computable in deterministic polynomial time under `encodeExactThreeCover`. -/
theorem computableInPolyTime_coreNumVerts :
    ComputableInPolyTime encodeExactThreeCover unaryUnit coreNumVerts := by
  have hid := computableInPolyTime_id encodeExactThreeCover
  exact (padd (pmul (pconst 6) (computableInPolyTime_coreM hid))
    (pmul (pconst 11) (computableInPolyTime_coreN hid))).of_eq fun _ ↦ rfl

/-- `coreTargetK` is computable in deterministic polynomial time under `encodeExactThreeCover`. -/
theorem computableInPolyTime_coreTargetK :
    ComputableInPolyTime encodeExactThreeCover unaryUnit coreTargetK := by
  have hid := computableInPolyTime_id encodeExactThreeCover
  exact (padd (pmul (pconst 2) (computableInPolyTime_coreM hid))
    (pmul (pconst 11) (pdiv (computableInPolyTime_coreN hid) (pconst 3)))).of_eq fun _ ↦ rfl

/-- The row-major adjacency-matrix encoding of `⟨coreNumVerts I, coreGraph I⟩` is computable
in deterministic polynomial time under `encodeExactThreeCover`. -/
theorem computableInPolyTime_encodeCoreGraph :
    ComputableInPolyTime encodeExactThreeCover (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph ⟨coreNumVerts I, coreGraph I⟩) := by
  have hid := computableInPolyTime_id encodeExactThreeCover
  have hNV := computableInPolyTime_coreNumVerts
  have hNV1 := (pfst (eb := unaryUnit)).comp hNV
  have hu := pdiv psnd hNV1; have hv := pmod psnd hNV1
  let coreBits : ExactThreeCoverInstance → List Bool := fun I ↦
    (List.range (coreNumVerts I * coreNumVerts I)).map fun idx ↦
      !(decide (idx / coreNumVerts I = idx % coreNumVerts I)) &&
        coreAdj I (idx / coreNumVerts I) (idx % coreNumVerts I)
  have hCoreBits : ComputableInPolyTime encodeExactThreeCover (id : List Bool → List Bool)
      coreBits :=
    (pmul hNV hNV).build_bool_list
      ((peq hu hv).not.and ((c_coreDirEdge (pfst.comp hid) hu hv).or
        (c_coreDirEdge (pfst.comp hid) hv hu)))
  refine hCoreBits.of_eq fun I ↦ (encodeFinGraph_eq_range (coreNumVerts I) (coreGraph I)
    (fun u v ↦ !(decide (u = v)) && coreAdj I u v)
    fun u v hu hv ↦ by simp [coreGraph, Fin.ext_iff, Bool.and_eq_true,
      decide_eq_false_iff_not]).symm

/-- Definitional expansion of `coreNumVerts`. -/
@[simp]
theorem coreNumVerts_def (I : ExactThreeCoverInstance) :
    coreNumVerts I = 6 * coreM I + 11 * coreN I := by rfl

/-- Definitional expansion of `coreTargetK`. -/
@[simp]
theorem coreTargetK_def (I : ExactThreeCoverInstance) :
    coreTargetK I = 2 * coreM I + 11 * (coreN I / 3) := by rfl

end Computability
