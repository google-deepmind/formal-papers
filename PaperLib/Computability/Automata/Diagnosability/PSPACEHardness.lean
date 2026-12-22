module

public import PaperLib.Computability.Automata.Diagnosability.Basic
public import PaperLib.Computability.Automata.Diagnosability.Encoding
public import PaperLib.Computability.Complexity.PSPACEHardness.Defs

import PaperLib.Computability.Automata.Diagnosability.HistoryCorrectness
import PaperLib.Computability.Automata.Diagnosability.HistoryEncoding
import PaperLib.Computability.Automata.Diagnosability.HistoryPolyTime
import PaperLib.Computability.Automata.Diagnosability.Reduction
import PaperLib.Computability.Complexity.CookLevin.SpaceSimulation
import PaperLib.Computability.Complexity.PSPACEHardness.Universality
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# $\mathrm{PSPACE}$-Hardness of Decentralized Co-Diagnosability

Establishes universal and same-carrier $\mathrm{PSPACE}$-hardness of decentralized
co-diagnosability (`deadlockDivergenceFreeCoDiagnosableLanguage` and `coDiagnosableLanguage`) under
standard Lean axioms via a polynomial-time many-one reduction from polynomial-space multi-stack
Turing machine acceptance to complete DFA family intersection emptiness (`FinDFAFamily`) and onward
to co-diagnosability (`FinDFAFamily.toCoDiagInstance`).

## Main declarations

- `Diagnosability.isUniversalPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage`
- `Diagnosability.isPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage`
- `Diagnosability.isUniversalPSPACEHard_coDiagnosableLanguage`
- `Diagnosability.isPSPACEHard_coDiagnosableLanguage`
- `Diagnosability.not_inP_deadlockDivergenceFreeCoDiagnosableLanguage_of_not_pEqPSPACE`
- `Diagnosability.not_inP_coDiagnosableLanguage_of_not_pEqPSPACE`
-/

public section

namespace Diagnosability

open Computability Turing HistoryDFA

/-! ### Section 1: Canonical Co-Diagnosability Encoding Validity and Decoding -/

section PolyTimeHelpers

private lemma encodeUnaryNat_def (n : ℕ) :
    encodeUnaryNat n = List.replicate n true ++ [false] := rfl

private lemma finCoDiagInstance_encode_def (I : FinCoDiagInstance) :
    FinCoDiagInstance.encode I =
      encodeUnaryNatList [I.stateCount, I.eventCount, I.numAgents, I.init.val] ++
        ((List.range I.stateCount).flatMap fun x ↦
          (List.range I.eventCount).flatMap fun e ↦
            (List.range I.stateCount).map fun y ↦
              if hx : x < I.stateCount then
                if he : e < I.eventCount then
                  if hy : y < I.stateCount then I.step ⟨x, hx⟩ ⟨e, he⟩ ⟨y, hy⟩ else false
                else false
              else false) ++
        ((List.range I.eventCount).map fun e ↦
          if he : e < I.eventCount then I.isFault ⟨e, he⟩ else false) ++
        ((List.range I.numAgents).flatMap fun i ↦
          (List.range I.eventCount).map fun e ↦
            if hi : i < I.numAgents then
              if he : e < I.eventCount then I.isObs ⟨i, hi⟩ ⟨e, he⟩ else false
            else false) := rfl

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma filter_range_downward_closed (m : ℕ) (P : ℕ → Bool)
    (hdown : ∀ a b, a ≤ b → P b = true → P a = true) :
    let c := ((List.range m).filter P).length
    c ≤ m ∧ (∀ j < c, P j = true) ∧ (c < m → P c = false) := by
  induction m with
  | zero => simp
  | succ m ih =>
    dsimp only at ih ⊢; rw [List.range_succ, List.filter_append]
    cases hPm : P m with
    | true =>
      have hall : ∀ j ∈ List.range m, P j = true := fun j hj ↦
        hdown j m (by simp only [List.mem_range] at hj; omega) hPm
      rw [List.filter_eq_self.mpr hall, List.filter_cons_of_pos (by simpa), List.filter_nil]
      simp only [List.length_append, List.length_range, List.length_singleton, le_refl, true_and]
      refine ⟨fun j hj ↦ ?_, fun hlt ↦ by omega⟩
      rcases eq_or_ne j m with rfl | hne
      · exact hPm
      · exact hall j (List.mem_range.mpr (by omega))
    | false =>
      rw [List.filter_cons_of_neg (by simpa), List.filter_nil, List.append_nil]
      refine ⟨ih.1.trans (by omega), ih.2.1, fun hlt ↦ ?_⟩
      by_cases hcm : ((List.range m).filter P).length < m
      · exact ih.2.2 hcm
      · rw [show ((List.range m).filter P).length = m by omega]; exact hPm

private def parseUnaryAt (w : List Bool) (start : ℕ) : ℕ :=
  ((List.range (w.length - start)).filter fun j ↦
    (List.range (j + 1)).all fun r ↦ w.getD (start + r) false).length

private lemma parseUnaryAt_spec (w : List Bool) (start : ℕ) :
    (start + parseUnaryAt w start < w.length →
      w.drop start = encodeUnaryNat (parseUnaryAt w start) ++
        w.drop (start + parseUnaryAt w start + 1)) ∧
    (∀ (n : ℕ) (rest : List Bool), w.drop start = encodeUnaryNat n ++ rest →
      parseUnaryAt w start = n ∧ start + n < w.length) := by
  let P : ℕ → Bool := fun j ↦ (List.range (j + 1)).all fun r ↦ w.getD (start + r) false
  have hfc := filter_range_downward_closed (w.length - start) P fun a b hab hb ↦ by
    simp only [P, List.all_eq_true, List.mem_range] at hb ⊢; exact fun r hr ↦ hb r (by omega)
  dsimp only at hfc
  change parseUnaryAt w start ≤ w.length - start ∧
    (∀ j < parseUnaryAt w start, P j = true) ∧
    (parseUnaryAt w start < w.length - start → P (parseUnaryAt w start) = false) at hfc
  constructor
  · intro hlt
    have htrue : ∀ r < parseUnaryAt w start, w.getD (start + r) false = true := fun r hr ↦ by
      have hPr := hfc.2.1 r hr; simp only [P, List.all_eq_true, List.mem_range] at hPr
      exact hPr r (by omega)
    have hfalse : w.getD (start + parseUnaryAt w start) false = false := by
      have hPn := hfc.2.2 (by omega); simp only [P, List.all_eq_false, List.mem_range] at hPn
      obtain ⟨r, hr, hrf⟩ := hPn
      rcases eq_or_ne r (parseUnaryAt w start) with rfl | hrn
      · exact Bool.eq_false_iff.mpr hrf
      · exact absurd (htrue r (by omega)) hrf
    refine List.ext_getElem (by simp [encodeUnaryNat_def]; omega) fun idx h1 h2 ↦ ?_
    simp only [List.length_drop] at h1; simp only [List.getElem_drop, encodeUnaryNat_def]
    by_cases hidx : idx < parseUnaryAt w start
    · have hget := htrue idx hidx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hget
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]; exact hget
    · rcases eq_or_ne idx (parseUnaryAt w start) with rfl | heq
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hfalse
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simpa using hfalse
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]; congr 1; simp; omega
  · intro n rest hdrop
    have hlen : n + 1 ≤ w.length - start := by
      have := congrArg List.length hdrop; simp [encodeUnaryNat_def] at this; omega
    have hget : ∀ r < n + 1, w.getD (start + r) false = decide (r < n) := fun r hr ↦ by
      have hg := congrArg (·[r]?) hdrop
      simp only [List.getElem?_drop, encodeUnaryNat_def] at hg
      rw [List.getD_eq_getElem?_getD, hg, List.getElem?_append_left (by simp; omega)]
      by_cases hrn : r < n
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]; simp [hrn]
      · obtain rfl : r = n := by omega
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
          List.getElem?_singleton]; simp
    have hP_lt : ∀ j < n, P j = true := fun j hj ↦ by
      simp only [P, List.all_eq_true, List.mem_range]; intro r hr
      rw [hget r (by omega), decide_eq_true (by omega)]
    have hPn : P n = false := by
      simp only [P, List.all_eq_false, List.mem_range]; refine ⟨n, by omega, ?_⟩
      rw [hget n (by omega)]; simp
    have hle1 : n ≤ parseUnaryAt w start := by
      by_contra hlt; push Not at hlt; have := hfc.2.2 (by omega)
      rw [hP_lt _ hlt] at this; cases this
    have hle2 : parseUnaryAt w start ≤ n := by
      by_contra hlt; push Not at hlt; have := hfc.2.1 n hlt; rw [hPn] at this; cases this
    exact ⟨by omega, by omega⟩

private lemma parseUnaryAt_cons_encoded (n : ℕ) (rest : List Bool) :
    parseUnaryAt (encodeUnaryNat n ++ rest) 0 = n :=
  ((parseUnaryAt_spec (encodeUnaryNat n ++ rest) 0).2 n rest (by simp)).1

private lemma parseUnaryAt_append_encode (l : List Bool) (n : ℕ) (rest : List Bool) :
    parseUnaryAt (l ++ encodeUnaryNat n ++ rest) l.length = n := by
  have hlen : parseUnaryAt (l ++ (encodeUnaryNat n ++ rest)) l.length =
      parseUnaryAt (encodeUnaryNat n ++ rest) 0 := by
    simp [parseUnaryAt, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  rw [List.append_assoc, hlen, parseUnaryAt_cons_encoded]

private lemma length_range_flatMap_const (n m : ℕ) (f : ℕ → List Bool)
    (hf : ∀ a < n, (f a).length = m) : ((List.range n).flatMap f).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih (fun a ha ↦ hf a (by omega)), hf n (by omega)]
    ring

private lemma getElem_range_flatMap (n m : ℕ) (f : ℕ → List Bool) (k : ℕ) (hk : k < n * m)
    (hf : ∀ a < n, (f a).length = m) (hk' : k < ((List.range n).flatMap f).length)
    (hrem : k % m < (f (k / m)).length) :
    ((List.range n).flatMap f)[k]'hk' = (f (k / m))[k % m]'hrem := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ihn =>
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk
    have hlen_pref := length_range_flatMap_const n m f (fun a ha ↦ hf a (by omega))
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hkn : k < n * m
    · rw [List.getElem_append_left (by omega)]
      exact ihn k hkn (fun a ha ↦ hf a (by omega)) (by omega) hrem
    · rw [List.getElem_append_right (by omega)]
      have hmul_s : (n + 1) * m = n * m + m := by ring
      have hdiv : k / m = n := (Nat.div_eq_iff hm).mpr ⟨by omega, by omega⟩
      have hmod : k - n * m = k % m := by
        have hdm := Nat.div_add_mod k m; rw [hdiv, Nat.mul_comm m n] at hdm; omega
      simp only [hlen_pref, hdiv, hmod]

private def coDiagSc (w : List Bool) : ℕ := parseUnaryAt w 0

private def coDiagS1 (w : List Bool) : ℕ := coDiagSc w + 1

private def coDiagEc (w : List Bool) : ℕ := parseUnaryAt w (coDiagS1 w)

private def coDiagS2 (w : List Bool) : ℕ := coDiagS1 w + coDiagEc w + 1

private def coDiagNa (w : List Bool) : ℕ := parseUnaryAt w (coDiagS2 w)

private def coDiagS3 (w : List Bool) : ℕ := coDiagS2 w + coDiagNa w + 1

private def coDiagInit (w : List Bool) : ℕ := parseUnaryAt w (coDiagS3 w)

private def coDiagS4 (w : List Bool) : ℕ := coDiagS3 w + coDiagInit w + 1

private def isValidCoDiagEncoding (w : List Bool) : Bool :=
  decide (coDiagS4 w ≤ w.length) && decide (coDiagInit w < coDiagSc w) &&
    decide (w.length - coDiagS4 w =
      coDiagSc w * (coDiagEc w * coDiagSc w) + coDiagEc w + coDiagNa w * coDiagEc w)

private lemma isValidCoDiagEncoding_iff (w : List Bool) :
    isValidCoDiagEncoding w = true ↔ ∃ I : FinCoDiagInstance, FinCoDiagInstance.encode I = w := by
  dsimp only [isValidCoDiagEncoding]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hs₄, hinit⟩, hrestLen⟩
    set sc := coDiagSc w; set s₁ := coDiagS1 w
    set ec := coDiagEc w; set s₂ := coDiagS2 w
    set na := coDiagNa w; set s₃ := coDiagS3 w
    set init := coDiagInit w; set s₄ := coDiagS4 w
    set rest := w.drop s₄
    have hs1_eq : s₁ = sc + 1 := rfl
    have hs2_eq : s₂ = s₁ + ec + 1 := rfl
    have hs3_eq : s₃ = s₂ + na + 1 := rfl
    have hs4_eq : s₄ = s₃ + init + 1 := rfl
    have h0 := (parseUnaryAt_spec w 0).1 (by change 0 + sc < w.length; omega)
    simp only [Nat.zero_add, List.drop_zero] at h0
    have h1 := (parseUnaryAt_spec w s₁).1 (by change s₁ + ec < w.length; omega)
    have h2 := (parseUnaryAt_spec w s₂).1 (by change s₂ + na < w.length; omega)
    have h3 := (parseUnaryAt_spec w s₃).1 (by change s₃ + init < w.length; omega)
    have hw_eq : w = encodeUnaryNatList [sc, ec, na, init] ++ rest := by
      simp only [encodeUnaryNatList_cons, encodeUnaryNatList_nil, List.append_nil,
        List.append_assoc]
      rw [h0]; change encodeUnaryNat sc ++ w.drop s₁ = _
      rw [h1]; change encodeUnaryNat sc ++ (encodeUnaryNat ec ++ w.drop s₂) = _
      rw [h2]; change encodeUnaryNat sc ++ (encodeUnaryNat ec ++
        (encodeUnaryNat na ++ w.drop s₃)) = _
      rw [h3]; rfl
    let I : FinCoDiagInstance := {
      stateCount := sc, eventCount := ec, numAgents := na,
      step := fun x e y ↦ rest.getD ((x.val * ec + e.val) * sc + y.val) false,
      init := ⟨init, hinit⟩, isFault := fun e ↦ rest.getD (sc * (ec * sc) + e.val) false,
      isObs := fun i e ↦ rest.getD (sc * (ec * sc) + ec + i.val * ec + e.val) false }
    refine ⟨I, ?_⟩
    rw [hw_eq, finCoDiagInstance_encode_def]; dsimp only [I]; simp only [List.append_assoc]
    refine congrArg (encodeUnaryNatList [sc, ec, na, init] ++ ·) ?_
    have hrest_len : rest.length = sc * (ec * sc) + ec + na * ec :=
      (List.length_drop).trans hrestLen
    have hlenA : ((List.range sc).flatMap fun x ↦ (List.range ec).flatMap fun e ↦
        (List.range sc).map fun y ↦ if hx : x < sc then if he : e < ec then if hy : y < sc then
          rest.getD ((x * ec + e) * sc + y) false else false else false else false).length =
        sc * (ec * sc) :=
      length_range_flatMap_const sc (ec * sc) _ fun _ _ ↦
        length_range_flatMap_const ec sc _ fun _ _ ↦ by simp
    have hlenB : ((List.range ec).map fun e ↦
        if he : e < ec then rest.getD (sc * (ec * sc) + e) false else false).length = ec := by
      simp
    have hlenC : ((List.range na).flatMap fun i ↦ (List.range ec).map fun e ↦
        if hi : i < na then if he : e < ec then
          rest.getD (sc * (ec * sc) + ec + i * ec + e) false else false else false).length =
        na * ec :=
      length_range_flatMap_const na ec _ fun _ _ ↦ by simp
    refine List.ext_getElem (by
        simp only [List.length_append, hlenA, hlenB, hlenC, hrest_len]; omega) fun idx h1' h2' ↦ ?_
    by_cases hA : idx < sc * (ec * sc)
    · rw [List.getElem_append_left (by omega)]
      have hsc : 0 < sc := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hA
      have hec : 0 < ec := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hA
      have hecsc : 0 < ec * sc := Nat.mul_pos hec hsc
      have hx : idx / (ec * sc) < sc := (Nat.div_lt_iff_lt_mul hecsc).mpr hA
      have hrem1 : idx % (ec * sc) < ec * sc := Nat.mod_lt _ hecsc
      have he : (idx % (ec * sc)) / sc < ec := (Nat.div_lt_iff_lt_mul hsc).mpr hrem1
      have hy : (idx % (ec * sc)) % sc < sc := Nat.mod_lt _ hsc
      have hy' : idx % sc < sc := by rwa [Nat.mod_mul_left_mod] at hy
      have hlen_inner : ((List.range ec).flatMap fun e ↦ (List.range sc).map fun y ↦
          if hx : idx / (ec * sc) < sc then if he : e < ec then if hy : y < sc then
            rest.getD ((idx / (ec * sc) * ec + e) * sc + y) false
          else false else false else false).length =
          ec * sc := length_range_flatMap_const ec sc _ fun _ _ ↦ by simp
      rw [getElem_range_flatMap sc (ec * sc) _ idx hA
          (fun _ _ ↦ length_range_flatMap_const ec sc _ fun _ _ ↦ by simp) (by omega)
          (by rw [hlen_inner]; exact hrem1),
        getElem_range_flatMap ec sc _ (idx % (ec * sc)) hrem1 (fun _ _ ↦ by simp)
          (by rw [hlen_inner]; exact hrem1) (by simp [hy'])]
      simp only [List.getElem_map, List.getElem_range, hx, he, hy, ↓reduceDIte]
      have hdecomp : ((idx / (ec * sc)) * ec + (idx % (ec * sc)) / sc) * sc +
          (idx % (ec * sc)) % sc = idx := by
        have h1d := Nat.div_add_mod idx (ec * sc); have h2d := Nat.div_add_mod (idx % (ec * sc)) sc
        calc ((idx / (ec * sc)) * ec + (idx % (ec * sc)) / sc) * sc + (idx % (ec * sc)) % sc
            = ec * sc * (idx / (ec * sc)) + (sc * ((idx % (ec * sc)) / sc) +
              (idx % (ec * sc)) % sc) := by ring
          _ = idx := by rw [h2d, h1d]
      rw [hdecomp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some]
    · rw [List.getElem_append_right (by rw [hlenA]; omega)]; simp only [hlenA]
      by_cases hB : idx - sc * (ec * sc) < ec
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, hB, ↓reduceDIte,
          show sc * (ec * sc) + (idx - sc * (ec * sc)) = idx by omega,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        have hC : idx - sc * (ec * sc) - ec < na * ec := by omega
        have hec : 0 < ec := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hC
        set k' := idx - sc * (ec * sc) - ec
        have hi : k' / ec < na := (Nat.div_lt_iff_lt_mul hec).mpr hC
        have he : k' % ec < ec := Nat.mod_lt k' hec
        rw [getElem_range_flatMap na ec _ k' hC (fun _ _ ↦ by simp) (by rw [hlenC]; exact hC)
          (by simp [he])]
        simp only [List.getElem_map, List.getElem_range, hi, he, ↓reduceDIte]
        have hdecomp : sc * (ec * sc) + ec + (k' / ec) * ec + k' % ec = idx := by
          have hdm := Nat.div_add_mod k' ec
          have hidx_eq : idx = sc * (ec * sc) + ec + k' := by omega
          calc sc * (ec * sc) + ec + (k' / ec) * ec + k' % ec
              = sc * (ec * sc) + ec + (ec * (k' / ec) + k' % ec) := by ring
            _ = idx := by rw [hdm, ← hidx_eq]
        rw [hdecomp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some]
  · rintro ⟨I, rfl⟩
    have hlen_u : ∀ m : ℕ, (encodeUnaryNat m).length = m + 1 := fun m ↦ by
      simp [encodeUnaryNat_def]
    let partA : List Bool :=
      (List.range I.stateCount).flatMap fun x ↦
        (List.range I.eventCount).flatMap fun e ↦
          (List.range I.stateCount).map fun y ↦
            if hx : x < I.stateCount then
              if he : e < I.eventCount then
                if hy : y < I.stateCount then I.step ⟨x, hx⟩ ⟨e, he⟩ ⟨y, hy⟩ else false
              else false
            else false
    let partB : List Bool :=
      (List.range I.eventCount).map fun e ↦
        if he : e < I.eventCount then I.isFault ⟨e, he⟩ else false
    let partC : List Bool :=
      (List.range I.numAgents).flatMap fun i ↦
        (List.range I.eventCount).map fun e ↦
          if hi : i < I.numAgents then
            if he : e < I.eventCount then I.isObs ⟨i, hi⟩ ⟨e, he⟩ else false
          else false
    let tail : List Bool := partA ++ partB ++ partC
    have henc_decomp :
        FinCoDiagInstance.encode I =
          encodeUnaryNat I.stateCount ++ (encodeUnaryNat I.eventCount ++
            (encodeUnaryNat I.numAgents ++ (encodeUnaryNat I.init.val ++ tail))) ∧
        tail.length = I.stateCount * (I.eventCount * I.stateCount) +
          I.eventCount + I.numAgents * I.eventCount := by
      refine ⟨?_, ?_⟩
      · rw [finCoDiagInstance_encode_def]
        simp only [tail, partA, partB, partC, encodeUnaryNatList_cons, encodeUnaryNatList_nil,
          List.append_nil, List.append_assoc]
      · have hlenA : partA.length = I.stateCount * (I.eventCount * I.stateCount) :=
          length_range_flatMap_const I.stateCount (I.eventCount * I.stateCount) _ fun _ _ ↦
            length_range_flatMap_const I.eventCount I.stateCount _ fun _ _ ↦ by simp
        have hlenB : partB.length = I.eventCount := by simp [partB]
        have hlenC : partC.length = I.numAgents * I.eventCount :=
          length_range_flatMap_const I.numAgents I.eventCount _ fun _ _ ↦ by simp
        simp only [tail, List.length_append, hlenA, hlenB, hlenC]
    rcases henc_decomp with ⟨henc, htail⟩
    have hsc : coDiagSc (FinCoDiagInstance.encode I) = I.stateCount := by
      change parseUnaryAt (FinCoDiagInstance.encode I) 0 = _
      rw [henc]; exact parseUnaryAt_cons_encoded I.stateCount _
    have hs1 : coDiagS1 (FinCoDiagInstance.encode I) = I.stateCount + 1 := by
      change coDiagSc _ + 1 = _; rw [hsc]
    have hec : coDiagEc (FinCoDiagInstance.encode I) = I.eventCount := by
      change parseUnaryAt _ (coDiagS1 _) = _; rw [hs1, henc]
      simpa [hlen_u, List.append_assoc] using
        parseUnaryAt_append_encode (encodeUnaryNat I.stateCount) I.eventCount _
    have hs2 : coDiagS2 (FinCoDiagInstance.encode I) = I.stateCount + 1 + I.eventCount + 1 := by
      change coDiagS1 _ + coDiagEc _ + 1 = _; rw [hs1, hec]
    have hna : coDiagNa (FinCoDiagInstance.encode I) = I.numAgents := by
      change parseUnaryAt _ (coDiagS2 _) = _; rw [hs2, henc]
      simpa [hlen_u, List.append_assoc, Nat.add_assoc] using parseUnaryAt_append_encode
        (encodeUnaryNat I.stateCount ++ encodeUnaryNat I.eventCount) I.numAgents _
    have hs3 : coDiagS3 (FinCoDiagInstance.encode I) =
        I.stateCount + 1 + I.eventCount + 1 + I.numAgents + 1 := by
      change coDiagS2 _ + coDiagNa _ + 1 = _; rw [hs2, hna]
    have hinit : coDiagInit (FinCoDiagInstance.encode I) = I.init.val := by
      change parseUnaryAt _ (coDiagS3 _) = _; rw [hs3, henc]
      simpa [hlen_u, List.append_assoc, Nat.add_assoc] using parseUnaryAt_append_encode
        (encodeUnaryNat I.stateCount ++ encodeUnaryNat I.eventCount ++
          encodeUnaryNat I.numAgents) I.init.val _
    have hs4 : coDiagS4 (FinCoDiagInstance.encode I) =
        I.stateCount + 1 + I.eventCount + 1 + I.numAgents + 1 + I.init.val + 1 := by
      change coDiagS3 _ + coDiagInit _ + 1 = _; rw [hs3, hinit]
    rw [hs4, hinit, hsc, hec, hna, henc]
    simp only [List.length_append, hlen_u, htail]
    refine ⟨⟨by omega, I.init.isLt⟩, by omega⟩

private theorem computableInPolyTime_parseUnaryAt :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ parseUnaryAt p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let encR := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length - p.2) :=
    ((pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk psnd).comp
      computableInPolyTime_sub_unary
  have hbit : ComputableInPolyTime encR encodeBool
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1.getD (q.1.1.2 + q.2) false) :=
    (((pfst.comp pfst).comp pfst).prodMk
      ((((pfst.comp pfst).comp psnd).prodMk psnd).comp computableInPolyTime_add_unary)).comp
      computableInPolyTime_list_getD
  exact hbound.count_lt ((psnd.comp computableInPolyTime_succ_unary).forall_lt hbit)

private theorem computableInPolyTime_isValidCoDiagEncoding :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isValidCoDiagEncoding := by
  let idB := (id : List Bool → List Bool)
  have hparseAt {f : List Bool → ℕ} (hf : ComputableInPolyTime idB unaryUnit f) :
      ComputableInPolyTime idB unaryUnit (fun w ↦ parseUnaryAt w (f w)) :=
    ((computableInPolyTime_id idB).prodMk hf).comp computableInPolyTime_parseUnaryAt
  have hstep {f g : List Bool → ℕ} (hf : ComputableInPolyTime idB unaryUnit f)
      (hg : ComputableInPolyTime idB unaryUnit g) :
      ComputableInPolyTime idB unaryUnit (fun w ↦ f w + g w + 1) :=
    ((hf.prodMk hg).comp computableInPolyTime_add_unary).comp computableInPolyTime_succ_unary
  have hlen : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hsc : ComputableInPolyTime idB unaryUnit coDiagSc := hparseAt (pconst 0)
  have hs1 : ComputableInPolyTime idB unaryUnit coDiagS1 :=
    hsc.comp computableInPolyTime_succ_unary
  have hec : ComputableInPolyTime idB unaryUnit coDiagEc := hparseAt hs1
  have hs2 : ComputableInPolyTime idB unaryUnit coDiagS2 := hstep hs1 hec
  have hna : ComputableInPolyTime idB unaryUnit coDiagNa := hparseAt hs2
  have hs3 : ComputableInPolyTime idB unaryUnit coDiagS3 := hstep hs2 hna
  have hinit : ComputableInPolyTime idB unaryUnit coDiagInit := hparseAt hs3
  have hs4 : ComputableInPolyTime idB unaryUnit coDiagS4 := hstep hs3 hinit
  have hrest : ComputableInPolyTime idB unaryUnit (fun w ↦ w.length - coDiagS4 w) :=
    ((hlen.prodMk hs4).comp computableInPolyTime_sub_unary).of_eq fun w ↦ by
      dsimp only [Function.comp_apply]
  have hexp : ComputableInPolyTime idB unaryUnit
      (fun w ↦ coDiagSc w * (coDiagEc w * coDiagSc w) + coDiagEc w + coDiagNa w * coDiagEc w) :=
    ((((hsc.prodMk ((hec.prodMk hsc).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_mul_unary).prodMk hec).comp computableInPolyTime_add_unary).prodMk
      ((hna.prodMk hec).comp computableInPolyTime_mul_unary) |>.comp computableInPolyTime_add_unary
  exact ((((hs4.prodMk hlen).comp computableInPolyTime_le_unary).and
    ((hinit.prodMk hsc).comp computableInPolyTime_lt_unary)).and
    ((hrest.prodMk hexp).comp computableInPolyTime_eq_unary)).of_eq fun w ↦ by
      dsimp only [isValidCoDiagEncoding, Function.comp_apply]

private noncomputable def decodeCoDiag (w : List Bool) : FinCoDiagInstance :=
  if h : isValidCoDiagEncoding w = true then
    Classical.choose ((isValidCoDiagEncoding_iff w).mp h)
  else nonDiagWitness

private theorem computableInPolyTime_decodeCoDiag :
    ComputableInPolyTime (id : List Bool → List Bool) FinCoDiagInstance.encode decodeCoDiag := by
  let idB := (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime idB idB (FinCoDiagInstance.encode ∘ decodeCoDiag) :=
    (ComputableInPolyTime.ite computableInPolyTime_isValidCoDiagEncoding
      (computableInPolyTime_id idB) (pconst (FinCoDiagInstance.encode nonDiagWitness))).of_eq
      fun w ↦ by
        dsimp only [Function.comp_apply, decodeCoDiag, idB]; split_ifs with h
        · exact (Classical.choose_spec ((isValidCoDiagEncoding_iff w).mp h)).symm
        · rfl
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := M.outputsFun }⟩

end PolyTimeHelpers

/-! ### Section 2: Universal and Same-Carrier $\mathrm{PSPACE}$-Hardness Theorems -/

section MainTheorems

private theorem isUniversalPSPACEHard_of_mem_iff (L_cd : Set FinCoDiagInstance)
    (hmem : ∀ F : FinDFAFamily, F.toCoDiagInstance ∈ L_cd ↔ F.IsIntersectionEmpty)
    (hnd : nonDiagWitness ∉ L_cd) :
    Computability.IsUniversalPSPACEHard FinCoDiagInstance.encode L_cd := by
  let L_bin : Set (List Bool) :=
    {w | ∃ I : FinCoDiagInstance, FinCoDiagInstance.encode I = w ∧ I ∈ L_cd}
  have hBool : Computability.IsPSPACEHard (id : List Bool → List Bool) L_bin := by
    intro L hL
    rcases (Computability.inPSPACE_iff (ea := (id : List Bool → List Bool))).mp hL with
      ⟨d, hdL, hp⟩
    rcases Computability.computableInPolySpace_iff.mp hp with ⟨p, hpSpace⟩
    rcases Computability.computableInSpace_iff.mp hpSpace with ⟨tm, e₁, e₂, hout⟩
    set M := compileFinTM2 tm
    let g : List Bool → FinCoDiagInstance :=
      fun x ↦ (buildHistoryDFAFamily e₁ e₂ M x (histSpaceBound M p x)).toCoDiagInstance
    have hg : ComputableInPolyTime (id : List Bool → List Bool) FinCoDiagInstance.encode g :=
      computableInPolyTime_encode_buildHistoryDFAFamily e₁ e₂ p
    have hg_bin : ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) (FinCoDiagInstance.encode ∘ g) := by
      rcases computableInPolyTime_iff.mp hg with ⟨Mg⟩
      exact computableInPolyTime_iff.mpr
        ⟨{ tm := Mg.tm, inputAlphabet := Mg.inputAlphabet, outputAlphabet := Mg.outputAlphabet,
           time := Mg.time, outputsFun := Mg.outputsFun }⟩
    refine Computability.polyTimeManyOneReducible_iff.mpr
      ⟨FinCoDiagInstance.encode ∘ g, hg_bin, fun x ↦ ?_⟩
    simp only [L_bin, Function.comp_apply, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨g x, rfl, (hmem _).mpr
        ((buildHistoryDFAFamily_isIntersectionEmpty_iff e₁ e₂ x (d x) (p.eval x.length)
          (histSpaceBound M p x) (length_le_histSpaceBound M p x)
          (poly_add_maxDepth_le_histSpaceBound M p x) (hout x)).mpr
          ((hdL x).mp hx))⟩
    · rintro ⟨I', hI'_enc, hI'_mem⟩
      obtain rfl := FinCoDiagInstance.encode_injective hI'_enc
      exact (hdL x).mpr
        ((buildHistoryDFAFamily_isIntersectionEmpty_iff e₁ e₂ x (d x) (p.eval x.length)
          (histSpaceBound M p x) (length_le_histSpaceBound M p x)
          (poly_add_maxDepth_le_histSpaceBound M p x) (hout x)).mp
          ((hmem _).mp hI'_mem))
  have hUniv : Computability.IsUniversalPSPACEHard (id : List Bool → List Bool) L_bin :=
    @Computability.IsPSPACEHard.isUniversalPSPACEHard_of_boolList L_bin hBool
  have hRed : PolyTimeManyOneReducible (id : List Bool → List Bool)
      FinCoDiagInstance.encode L_bin L_cd := by
    refine Computability.polyTimeManyOneReducible_iff.mpr
      ⟨decodeCoDiag, computableInPolyTime_decodeCoDiag, fun w ↦ ?_⟩
    simp only [L_bin, Set.mem_ofPred_eq, decodeCoDiag]
    split_ifs with hv
    · constructor
      · rintro ⟨I, hI_enc, hI_mem⟩
        have hspec := Classical.choose_spec ((isValidCoDiagEncoding_iff w).mp hv)
        obtain rfl := FinCoDiagInstance.encode_injective (hI_enc.trans hspec.symm)
        exact hI_mem
      · intro hmem_c
        exact ⟨_, Classical.choose_spec ((isValidCoDiagEncoding_iff w).mp hv), hmem_c⟩
    · constructor
      · rintro ⟨I, hI_enc, _⟩
        exact absurd ((isValidCoDiagEncoding_iff w).mpr ⟨I, hI_enc⟩) hv
      · intro hmem_nd
        exact absurd hmem_nd hnd
  exact fun {α αΓ} _ ea L' hL' ↦ hUniv.of_manyOneReducible hRed ea L' hL'

/-- Universal $\mathrm{PSPACE}$-hardness of deadlock-free, divergence-free decentralized
co-diagnosability (`deadlockDivergenceFreeCoDiagnosableLanguage`) across all finite-alphabet
encodings. -/
theorem isUniversalPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage :
    Computability.IsUniversalPSPACEHard FinCoDiagInstance.encode
      deadlockDivergenceFreeCoDiagnosableLanguage :=
  isUniversalPSPACEHard_of_mem_iff deadlockDivergenceFreeCoDiagnosableLanguage
    FinDFAFamily.toCoDiagInstance_mem_deadlockDivergenceFreeCoDiagnosableLanguage_iff
    (fun h ↦ nonDiagWitness_not_mem_coDiagnosableLanguage
      (deadlockDivergenceFreeCoDiagnosableLanguage_subset h))

/-- Same-carrier $\mathrm{PSPACE}$-hardness of `deadlockDivergenceFreeCoDiagnosableLanguage` on
`FinCoDiagInstance.encode`. -/
theorem isPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage :
    Computability.IsPSPACEHard FinCoDiagInstance.encode
      deadlockDivergenceFreeCoDiagnosableLanguage :=
  isUniversalPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage.isPSPACEHard

/-- Universal $\mathrm{PSPACE}$-hardness of decentralized co-diagnosability
(`coDiagnosableLanguage`) across all finite-alphabet encodings. -/
theorem isUniversalPSPACEHard_coDiagnosableLanguage :
    Computability.IsUniversalPSPACEHard FinCoDiagInstance.encode coDiagnosableLanguage :=
  isUniversalPSPACEHard_of_mem_iff coDiagnosableLanguage
    FinDFAFamily.toCoDiagInstance_mem_coDiagnosableLanguage_iff
    nonDiagWitness_not_mem_coDiagnosableLanguage

/-- Same-carrier $\mathrm{PSPACE}$-hardness of `coDiagnosableLanguage` on
`FinCoDiagInstance.encode`. -/
theorem isPSPACEHard_coDiagnosableLanguage :
    Computability.IsPSPACEHard FinCoDiagInstance.encode coDiagnosableLanguage :=
  isUniversalPSPACEHard_coDiagnosableLanguage.isPSPACEHard

/-- If $\mathrm{P} \neq \mathrm{PSPACE}$, then deadlock-free, divergence-free decentralized
co-diagnosability is not decidable in deterministic polynomial time. -/
theorem not_inP_deadlockDivergenceFreeCoDiagnosableLanguage_of_not_pEqPSPACE
    (h : ¬ Computability.PEqPSPACE) :
    ¬ Computability.InP FinCoDiagInstance.encode deadlockDivergenceFreeCoDiagnosableLanguage :=
  isUniversalPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage.not_inP_of_not_pEqPSPACE h

/-- If $\mathrm{P} \neq \mathrm{PSPACE}$, then decentralized co-diagnosability is not decidable
in deterministic polynomial time. -/
theorem not_inP_coDiagnosableLanguage_of_not_pEqPSPACE (h : ¬ Computability.PEqPSPACE) :
    ¬ Computability.InP FinCoDiagInstance.encode coDiagnosableLanguage :=
  isUniversalPSPACEHard_coDiagnosableLanguage.not_inP_of_not_pEqPSPACE h

end MainTheorems

end Diagnosability
