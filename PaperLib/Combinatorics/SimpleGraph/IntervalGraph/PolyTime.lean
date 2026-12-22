module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Comparability
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Card

/-!
# Polynomial-Time Greedy Orientation and Fishburn Interval Reconstruction

This module implements bit-matrix polynomial-time (`Computability.ComputableInPolyTime`)
algorithms on `SimpleGraph.FinGraph` using the strictly finite-alphabet combinators of
`PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine`:

1. **Implication-class BFS expansion
   (`PaperLib.Combinatorics.IntervalGraph.implicationClassBits`)**: computes the `n × n`
   bit-matrix of `PaperLib.Combinatorics.IntervalGraph.ImplicationClass H (u, v)` via `n * n`
   iterations of `Computability.iterUnary`.
2. **Greedy comparability orientation
   (`PaperLib.Combinatorics.IntervalGraph.orientComparabilityBits`)**: maintains an
   `(E_rem, F_acc)` state of `2 * n * n` bits over `n * n` steps, repeatedly extracting an
   implication class and removing both directions from `E_rem`, proved polynomial-time computable
   and sound on all comparability graphs.
3. **Complement graph and Fishburn endpoints
   (`PaperLib.Combinatorics.IntervalGraph.complFinGraphBits`,
   `PaperLib.Combinatorics.IntervalGraph.intervalRepLeft`,
   `PaperLib.Combinatorics.IntervalGraph.intervalRepRight`)**: computes `Gᶜ` and the canonical
   Fishburn interval endpoints `[intervalRepLeft G x, intervalRepRight G x)` in polynomial time,
   proved correct on every `C_4`-free co-comparability graph and inhabited on `pathGraph 4`, plus
   direct interval-graph specializations
   (`PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.isComparabilityGraph_compl`,
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.not_nonempty_cycleGraph_four_embedding`,
   `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.intervalRep_correct`).

## Main declarations

- `PaperLib.Combinatorics.IntervalGraph.implicationClassBits`,
  `PaperLib.Combinatorics.IntervalGraph.implicationClassBits_def`,
  `PaperLib.Combinatorics.IntervalGraph.length_implicationClassBits`,
  `PaperLib.Combinatorics.IntervalGraph.computableInPolyTime_implicationClassBits`,
  `PaperLib.Combinatorics.IntervalGraph.getD_implicationClassBits_iff`.
- `PaperLib.Combinatorics.IntervalGraph.orientComparabilityBits`,
  `PaperLib.Combinatorics.IntervalGraph.orientComparabilityBits_def`,
  `PaperLib.Combinatorics.IntervalGraph.length_orientComparabilityBits`,
  `PaperLib.Combinatorics.IntervalGraph.computableInPolyTime_orientComparabilityBits`,
  `PaperLib.Combinatorics.IntervalGraph.orientComparabilityBits_isTransitiveOrientation`.
- `PaperLib.Combinatorics.IntervalGraph.complFinGraphBits`,
  `PaperLib.Combinatorics.IntervalGraph.complFinGraphBits_def`,
  `PaperLib.Combinatorics.IntervalGraph.computableInPolyTime_complFinGraphBits`,
  `PaperLib.Combinatorics.IntervalGraph.intervalRepLeft`,
  `PaperLib.Combinatorics.IntervalGraph.intervalRepLeft_def`,
  `PaperLib.Combinatorics.IntervalGraph.intervalRepRight`,
  `PaperLib.Combinatorics.IntervalGraph.intervalRepRight_def`,
  `PaperLib.Combinatorics.IntervalGraph.computableInPolyTime_intervalRepLeft`,
  `PaperLib.Combinatorics.IntervalGraph.computableInPolyTime_intervalRepRight`,
  `PaperLib.Combinatorics.IntervalGraph.intervalRep_correct`,
  `PaperLib.Combinatorics.IntervalGraph.intervalRep_correct_pathGraph_four`.
- `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.isComparabilityGraph_compl`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.not_nonempty_cycleGraph_four_embedding`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.intervalRep_correct`.

## References

* Rain Jiang, Kai Jiang, Minghui Jiang, *Partitioning an interval graph into subgraphs with
  small claws*, arXiv:2109.11498 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open SimpleGraph Computability

/-! ### Section 1: Local Combinators and Matrix-Index Helpers -/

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

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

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

private lemma ofEncodeEq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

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

private lemma getD_encodeFinGraph_eq_decide (I : FinGraph) (i j : Fin I.1) :
    (encodeFinGraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma getD_encodeFinGraph_iff (I : FinGraph) (i j : Fin I.1) :
    (encodeFinGraph I).getD (i.val * I.1 + j.val) false = true ↔ I.2.Adj i j := by
  rw [getD_encodeFinGraph_eq_decide]
  let _ := Classical.decRel I.2.Adj
  exact decide_eq_true_iff

private lemma getD_map_range {m k : ℕ} (f : ℕ → Bool) (hk : k < m) :
    ((List.range m).map f).getD k false = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private lemma mul_add_div_eq {n u v : ℕ} (hn : 0 < n) (hv : v < n) : (u * n + v) / n = u := by
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, add_zero]

private lemma mul_add_mod_eq {n u v : ℕ} (hv : v < n) : (u * n + v) % n = v := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private lemma div_add_mod_eq (n k : ℕ) : (k / n) * n + k % n = k := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod k n

private lemma computableInPolyTime_finGraph_numVertices :
    ComputableInPolyTime encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((computableInPolyTime_length encodeFinGraph).comp computableInPolyTime_isqrt_unary).of_eq
    fun G ↦ by dsimp only [Function.comp_apply]; rw [length_encodeFinGraph, Nat.sqrt_eq]

/-! ### Section 2: Bit-Matrix Implication-Class Expansion -/

private def implicationClassInit (n u v : ℕ) : List Bool :=
  (List.range (n * n)).map fun m ↦ decide (m / n = u) && decide (m % n = v)

private def implicationClassStep (p : ((ℕ × List Bool) × (ℕ × ℕ)) × ℕ) (S : List Bool) :
    List Bool :=
  let n := p.1.1.1
  let E := p.1.1.2
  (List.range (n * n)).map fun m ↦
    let q₁ := m / n
    let q₂ := m % n
    S.getD m false ||
      (List.range n).any fun w ↦
        (S.getD (q₁ * n + w) false && E.getD (q₁ * n + w) false &&
          E.getD (q₁ * n + q₂) false && !(E.getD (w * n + q₂) false)) ||
        (S.getD (w * n + q₂) false && E.getD (w * n + q₂) false &&
          E.getD (q₁ * n + q₂) false && !(E.getD (q₁ * n + w) false))

/-- Row-major `n × n` bit-matrix of `ImplicationClass H (u, v)` computed from the `n × n`
adjacency bit-matrix `E` via `n * n` bounded expansion steps of `ForcingStep`. -/
@[expose]
def implicationClassBits (n : ℕ) (E : List Bool) (u v : ℕ) : List Bool :=
  let init : (ℕ × List Bool) × (ℕ × ℕ) → List Bool := fun x ↦
    (List.range (x.1.1 * x.1.1)).map fun m ↦
      decide (m / x.1.1 = x.2.1) && decide (m % x.1.1 = x.2.2)
  let step : (((ℕ × List Bool) × (ℕ × ℕ)) × ℕ) × List Bool → List Bool := fun q ↦
    let p := q.1
    let S := q.2
    let m₀ := p.1.1.1
    let E₀ := p.1.1.2
    (List.range (m₀ * m₀)).map fun m ↦
      let q₁ := m / m₀
      let q₂ := m % m₀
      S.getD m false ||
        (List.range m₀).any fun w ↦
          (S.getD (q₁ * m₀ + w) false && E₀.getD (q₁ * m₀ + w) false &&
            E₀.getD (q₁ * m₀ + q₂) false && !(E₀.getD (w * m₀ + q₂) false)) ||
          (S.getD (w * m₀ + q₂) false && E₀.getD (w * m₀ + q₂) false &&
            E₀.getD (q₁ * m₀ + q₂) false && !(E₀.getD (q₁ * m₀ + w) false))
  iterUnary step init ((n, E), (u, v)) (n * n)

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.implicationClassBits`. -/
lemma implicationClassBits_def (n : ℕ) (E : List Bool) (u v : ℕ) :
    implicationClassBits n E u v =
      (let init : (ℕ × List Bool) × (ℕ × ℕ) → List Bool := fun x ↦
         (List.range (x.1.1 * x.1.1)).map fun m ↦
           decide (m / x.1.1 = x.2.1) && decide (m % x.1.1 = x.2.2)
       let step : (((ℕ × List Bool) × (ℕ × ℕ)) × ℕ) × List Bool → List Bool := fun q ↦
         let p := q.1
         let S := q.2
         let m₀ := p.1.1.1
         let E₀ := p.1.1.2
         (List.range (m₀ * m₀)).map fun m ↦
           let q₁ := m / m₀
           let q₂ := m % m₀
           S.getD m false ||
             (List.range m₀).any fun w ↦
               (S.getD (q₁ * m₀ + w) false && E₀.getD (q₁ * m₀ + w) false &&
                 E₀.getD (q₁ * m₀ + q₂) false && !(E₀.getD (w * m₀ + q₂) false)) ||
               (S.getD (w * m₀ + q₂) false && E₀.getD (w * m₀ + q₂) false &&
                 E₀.getD (q₁ * m₀ + q₂) false && !(E₀.getD (q₁ * m₀ + w) false))
       iterUnary step init ((n, E), (u, v)) (n * n)) := rfl

private lemma length_iterUnary_implicationClassStep (n : ℕ) (E : List Bool) (u v t : ℕ) :
    (iterUnary (fun q ↦ implicationClassStep q.1 q.2)
      (fun x ↦ implicationClassInit x.1.1 x.2.1 x.2.2)
      ((n, E), (u, v)) t).length = n * n := by
  cases t <;> simp [iterUnary_zero, iterUnary_succ, implicationClassInit, implicationClassStep]

/-- `implicationClassBits n E u v` always has length `n * n`. -/
@[simp, grind =]
lemma length_implicationClassBits (n : ℕ) (E : List Bool) (u v : ℕ) :
    (implicationClassBits n E u v).length = n * n :=
  length_iterUnary_implicationClassStep n E u v (n * n)

/-- `implicationClassBits` is computable in polynomial time. -/
theorem computableInPolyTime_implicationClassBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (encodeProdList unaryUnit unaryUnit))
      id (fun x ↦ implicationClassBits x.1.1 x.1.2 x.2.1 x.2.2) := by
  let encX := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (encodeProdList unaryUnit unaryUnit)
  let encK := encodeProdList encX unaryUnit
  let encS := encodeProdList encK (id : List Bool → List Bool)
  let encM := encodeProdList encS unaryUnit
  let encW := encodeProdList encM unaryUnit
  have hnX : ComputableInPolyTime encX unaryUnit (fun x ↦ x.1.1) := pfst.comp pfst
  have huX : ComputableInPolyTime encX unaryUnit (fun x ↦ x.2.1) := psnd.comp pfst
  have hvX : ComputableInPolyTime encX unaryUnit (fun x ↦ x.2.2) := psnd.comp psnd
  have hboundX : ComputableInPolyTime encX unaryUnit (fun x ↦ x.1.1 * x.1.1) := pmul hnX hnX
  have hmK : ComputableInPolyTime encK unaryUnit (fun q ↦ q.2) := psnd
  have hnK : ComputableInPolyTime encK unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hnX
  have hinit : ComputableInPolyTime encX id (fun x ↦ implicationClassInit x.1.1 x.2.1 x.2.2) :=
    (hboundX.build_bool_list
      ((peq (pdiv hmK hnK) (pfst.comp huX)).and (peq (pmod hmK hnK) (pfst.comp hvX)))).of_eq
      fun _ ↦ rfl
  have hEX : ComputableInPolyTime encX id (fun x ↦ x.1.2) := pfst.comp psnd
  have hnM : ComputableInPolyTime encM unaryUnit (fun q ↦ q.1.1.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp hnX
  have hEM : ComputableInPolyTime encM id (fun q ↦ q.1.1.1.1.2) :=
    (pfst.comp (pfst.comp pfst)).comp hEX
  have hSM : ComputableInPolyTime encM id (fun q ↦ q.1.2) := pfst.comp psnd
  have hmM : ComputableInPolyTime encM unaryUnit (fun q ↦ q.2) := psnd
  have hnW : ComputableInPolyTime encW unaryUnit (fun q ↦ q.1.1.1.1.1.1) := pfst.comp hnM
  have hEW : ComputableInPolyTime encW id (fun q ↦ q.1.1.1.1.1.2) := pfst.comp hEM
  have hSW : ComputableInPolyTime encW id (fun q ↦ q.1.1.2) := pfst.comp hSM
  have hmW : ComputableInPolyTime encW unaryUnit (fun q ↦ q.1.2) := pfst.comp hmM
  have hwW : ComputableInPolyTime encW unaryUnit (fun q ↦ q.2) := psnd
  have hq1W := pdiv hmW hnW
  have hq2W := pmod hmW hnW
  have idx1w := padd (pmul hq1W hnW) hwW
  have idxwq2 := padd (pmul hwW hnW) hq2W
  have idx12 := padd (pmul hq1W hnW) hq2W
  have hbranchA :=
    (((pgetD hSW idx1w).and (pgetD hEW idx1w)).and (pgetD hEW idx12)).and
      (pgetD hEW idxwq2).not
  have hbranchB :=
    (((pgetD hSW idxwq2).and (pgetD hEW idxwq2)).and (pgetD hEW idx12)).and
      (pgetD hEW idx1w).not
  have hany : ComputableInPolyTime encM encodeBool
      (fun q ↦ (List.range q.1.1.1.1.1).any fun w ↦
        ((q.1.2.getD ((q.2 / q.1.1.1.1.1) * q.1.1.1.1.1 + w) false &&
          q.1.1.1.1.2.getD ((q.2 / q.1.1.1.1.1) * q.1.1.1.1.1 + w) false &&
          q.1.1.1.1.2.getD ((q.2 / q.1.1.1.1.1) * q.1.1.1.1.1 + q.2 % q.1.1.1.1.1) false &&
          !(q.1.1.1.1.2.getD (w * q.1.1.1.1.1 + q.2 % q.1.1.1.1.1) false)) ||
         (q.1.2.getD (w * q.1.1.1.1.1 + q.2 % q.1.1.1.1.1) false &&
          q.1.1.1.1.2.getD (w * q.1.1.1.1.1 + q.2 % q.1.1.1.1.1) false &&
          q.1.1.1.1.2.getD ((q.2 / q.1.1.1.1.1) * q.1.1.1.1.1 + q.2 % q.1.1.1.1.1) false &&
          !(q.1.1.1.1.2.getD ((q.2 / q.1.1.1.1.1) * q.1.1.1.1.1 + w) false)))) :=
    hnM.exists_lt (hbranchA.or hbranchB)
  have hstep : ComputableInPolyTime encS id (fun q ↦ implicationClassStep q.1 q.2) :=
    ((pfst.comp (pfst.comp hboundX)).build_bool_list ((pgetD hSM hmM).or hany)).of_eq
      fun _ ↦ rfl
  refine (hboundX.iterate_unary hinit hstep (Polynomial.X * Polynomial.X) fun x j _ ↦ ?_).of_eq
    fun _ ↦ rfl
  rw [length_iterUnary_implicationClassStep, Polynomial.eval_mul, Polynomial.eval_X]
  have hnx : x.1.1 ≤ (encX x).length := by
    simp only [encX, length_encodeProdList, length_unaryUnit, id_eq]; omega
  exact Nat.mul_le_mul hnx hnx

/-- Exact correctness of `implicationClassBits`: when `E` encodes `H : SimpleGraph (Fin n)`,
entry `(p, q)` of `implicationClassBits n E u.1 v.1` is `true` iff
`(p, q) ∈ ImplicationClass H (u, v)`. -/
theorem getD_implicationClassBits_iff {n : ℕ} {H : SimpleGraph (Fin n)} {E : List Bool}
    (hE : ∀ i j : Fin n, E.getD (i.val * n + j.val) false = true ↔ H.Adj i j)
    (u v p q : Fin n) :
    (implicationClassBits n E u.val v.val).getD (p.val * n + q.val) false = true ↔
      (p, q) ∈ ImplicationClass H (u, v) := by
  let step : (((ℕ × List Bool) × (ℕ × ℕ)) × ℕ) × List Bool → List Bool :=
    fun r ↦ implicationClassStep r.1 r.2
  let init : (ℕ × List Bool) × (ℕ × ℕ) → List Bool :=
    fun x ↦ implicationClassInit x.1.1 x.2.1 x.2.2
  let x₀ : (ℕ × List Bool) × (ℕ × ℕ) := ((n, E), (u.val, v.val))
  let T (t : ℕ) : List Bool := iterUnary step init x₀ t
  have hlen : ∀ t, (T t).length = n * n := fun t ↦
    length_iterUnary_implicationClassStep n E u.val v.val t
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hE_false : ∀ i j : Fin n, E.getD (i.val * n + j.val) false = false ↔ ¬ H.Adj i j :=
    fun i j ↦ by rw [← Bool.not_eq_true, not_iff_not]; exact hE i j
  have hT_succ : ∀ t (a b : Fin n),
      (T (t + 1)).getD (a.val * n + b.val) false = true ↔
        (T t).getD (a.val * n + b.val) false = true ∨
        ∃ w : Fin n,
          ((T t).getD (a.val * n + w.val) false = true ∧ H.Adj a w ∧ H.Adj a b ∧ ¬ H.Adj w b) ∨
          ((T t).getD (w.val * n + b.val) false = true ∧ H.Adj w b ∧ H.Adj a b ∧ ¬ H.Adj a w) := by
    intro t a b
    have hab_lt : a.val * n + b.val < n * n := by nlinarith [a.isLt, b.isLt]
    have hsucc : T (t + 1) = implicationClassStep (x₀, t) (T t) := iterUnary_succ step init x₀ t
    rw [hsucc]
    dsimp only [implicationClassStep, x₀]
    rw [getD_map_range _ hab_lt, mul_add_div_eq hpos b.isLt, mul_add_mod_eq b.isLt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.mem_range]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨w, hw, (⟨⟨⟨hSw, hEw⟩, hEab⟩, hEwb⟩ | ⟨⟨⟨hSw, hEw⟩, hEab⟩, hEaw⟩)⟩
      · exact ⟨⟨w, hw⟩, Or.inl ⟨hSw, (hE a ⟨w, hw⟩).mp hEw, (hE a b).mp hEab,
          (hE_false ⟨w, hw⟩ b).mp hEwb⟩⟩
      · exact ⟨⟨w, hw⟩, Or.inr ⟨hSw, (hE ⟨w, hw⟩ b).mp hEw, (hE a b).mp hEab,
          (hE_false a ⟨w, hw⟩).mp hEaw⟩⟩
    · rintro ⟨w, ⟨hSw, h1, h2, h3⟩ | ⟨hSw, h1, h2, h3⟩⟩
      · exact ⟨w.val, w.isLt, Or.inl ⟨⟨⟨hSw, (hE a w).mpr h1⟩, (hE a b).mpr h2⟩,
          (hE_false w b).mpr h3⟩⟩
      · exact ⟨w.val, w.isLt, Or.inr ⟨⟨⟨hSw, (hE w b).mpr h1⟩, (hE a b).mpr h2⟩,
          (hE_false a w).mpr h3⟩⟩
  have hsound : ∀ t (a b : Fin n), (T t).getD (a.val * n + b.val) false = true →
      (a, b) ∈ ImplicationClass H (u, v) := by
    intro t
    induction t with
    | zero =>
      intro a b h
      dsimp only [T] at h
      rw [iterUnary_zero] at h
      dsimp only [init, implicationClassInit, x₀] at h
      have hab_lt : a.val * n + b.val < n * n := by nlinarith [a.isLt, b.isLt]
      rw [getD_map_range _ hab_lt, mul_add_div_eq hpos b.isLt, mul_add_mod_eq b.isLt] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : a = u := Fin.ext h.1
      have hb : b = v := Fin.ext h.2
      rw [ha, hb]
      exact implicationClass_self H (u, v)
    | succ t ih =>
      intro a b h
      rcases (hT_succ t a b).mp h with hprev | ⟨w, ⟨hSw, h1, h2, h3⟩ | ⟨hSw, h1, h2, h3⟩⟩
      · exact ih a b hprev
      · exact mem_implicationClass_trans (ih a w hSw)
          (Relation.ReflTransGen.single ⟨h1, h2, Or.inl ⟨rfl, h3⟩⟩)
      · exact mem_implicationClass_trans (ih w b hSw)
          (Relation.ReflTransGen.single ⟨h1, h2, Or.inr ⟨rfl, fun hwa ↦ h3 hwa.symm⟩⟩)
  let setAt (t : ℕ) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun pq ↦ (T t).getD (pq.1.val * n + pq.2.val) false = true
  have hmono_set : ∀ t, setAt t ⊆ setAt (t + 1) := by
    intro t ⟨a, b⟩ h
    simp only [setAt, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact (hT_succ t a b).mpr (Or.inl h)
  have huv0 : (u, v) ∈ setAt 0 := by
    simp only [setAt, Finset.mem_filter, Finset.mem_univ, true_and, T]
    rw [iterUnary_zero]
    dsimp only [init, implicationClassInit, x₀]
    rw [getD_map_range _
        (by nlinarith [u.isLt, v.isLt]), mul_add_div_eq hpos v.isLt, mul_add_mod_eq v.isLt]
    simp
  have hstab : ∃ t < n * n, setAt t = setAt (t + 1) := by
    by_contra hnot
    push Not at hnot
    have hgrow : ∀ k ≤ n * n, k + 1 ≤ (setAt k).card := by
      intro k hk
      induction k with
      | zero => exact Finset.card_pos.mpr ⟨(u, v), huv0⟩
      | succ k ih =>
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hmono_set k, hnot k (by omega)⟩)
        have ihk := ih (by omega)
        omega
    have hbig := hgrow (n * n) le_rfl
    have hle : (setAt (n * n)).card ≤ n * n := by
      simpa [Fintype.card_fin] using (Finset.card_le_univ (setAt (n * n)))
    omega
  obtain ⟨t, ht, hfix⟩ := hstab
  have hT_eq : T (t + 1) = T t := by
    refine List.ext_getElem (by rw [hlen, hlen]) fun k hk1 hk2 ↦ ?_
    have hk_nn : k < n * n := by rw [← hlen t]; exact hk2
    let a : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk_nn⟩
    let b : Fin n := ⟨k % n, Nat.mod_lt k hpos⟩
    have hmul : a.val * n + b.val = k := div_add_mod_eq n k
    have hset : (a, b) ∈ setAt (t + 1) ↔ (a, b) ∈ setAt t := by rw [hfix]
    simp only [setAt, Finset.mem_filter, Finset.mem_univ, true_and, hmul] at hset
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at hset
    exact Bool.eq_iff_iff.mpr hset
  have hT_add : ∀ d, T (t + d) = T t := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hstep_d : T (t + d + 1) = implicationClassStep (x₀, t + d) (T (t + d)) :=
        iterUnary_succ step init x₀ _
      have hstep_0 : T (t + 1) = implicationClassStep (x₀, t) (T t) :=
        iterUnary_succ step init x₀ t
      rw [← Nat.add_assoc, hstep_d, ih]
      have hign : implicationClassStep (x₀, t + d) (T t) = implicationClassStep (x₀, t) (T t) := rfl
      rw [hign, ← hstep_0, hT_eq]
  have hT_end : T (n * n) = T t := by
    rw [show n * n = t + (n * n - t) by omega]
    exact hT_add (n * n - t)
  have himp_eq : implicationClassBits n E u.val v.val = T (n * n) := rfl
  refine ⟨fun h ↦ hsound (n * n) p q (by rwa [← himp_eq]), fun hpq ↦ ?_⟩
  have hcl : ∀ a b : Fin n, (a, b) ∈ ImplicationClass H (u, v) → (a, b) ∈ setAt t := by
    intro a b hab
    have hall : ∀ r : Fin n × Fin n,
        Relation.ReflTransGen (ForcingStep H) (u, v) r → r ∈ setAt t := by
      intro r hr
      induction hr with
      | refl =>
        have hsub : ∀ k, setAt 0 ⊆ setAt k := by
          intro k; induction k with
          | zero => exact Finset.Subset.rfl
          | succ k ihk => exact ihk.trans (hmono_set k)
        exact hsub t huv0
      | @tail c d hcd hs ih =>
        rw [hfix]
        rcases c with ⟨c₁, c₂⟩
        rcases d with ⟨d₁, d₂⟩
        rcases hs with ⟨h1, h2, ⟨heq, hna⟩ | ⟨heq, hna⟩⟩
        · dsimp only at h1 h2 heq hna
          subst heq
          simp only [setAt, Finset.mem_filter, Finset.mem_univ, true_and] at ih ⊢
          exact (hT_succ t c₁ d₂).mpr (Or.inr ⟨c₂, Or.inl ⟨ih, h1, h2, hna⟩⟩)
        · dsimp only at h1 h2 heq hna
          subst heq
          simp only [setAt, Finset.mem_filter, Finset.mem_univ, true_and] at ih ⊢
          exact (hT_succ t d₁ c₂).mpr (Or.inr ⟨c₁, Or.inr ⟨ih, h1, h2, fun h' ↦ hna h'.symm⟩⟩)
    exact hall (a, b) hab
  have hmem := hcl p q hpq
  simp only [setAt, Finset.mem_filter, Finset.mem_univ, true_and, ← hT_end] at hmem
  rwa [himp_eq]

/-! ### Section 3: Greedy Bit-Matrix Comparability Orientation in Polynomial Time -/

private noncomputable def orientInit (G : FinGraph) : List Bool :=
  encodeFinGraph G ++ List.replicate (G.1 * G.1) false

/-- Greedy implication-class transitive orientation on `G : FinGraph`, returning the `G.1 * G.1`
row-major orientation bit-matrix `F_acc`. -/
@[expose]
noncomputable def orientComparabilityBits (G : FinGraph) : List Bool :=
  let init : FinGraph → List Bool := fun H ↦ encodeFinGraph H ++ List.replicate (H.1 * H.1) false
  let step : (FinGraph × ℕ) × List Bool → List Bool := fun q ↦
    let H := q.1.1
    let k := q.1.2
    let st := q.2
    let n := H.1
    if st.getD k false then
      let B := implicationClassBits n st (k / n) (k % n)
      (List.range (2 * (n * n))).map fun idx ↦
        if idx < n * n then
          st.getD idx false && !(B.getD idx false) && !(B.getD ((idx % n) * n + idx / n) false)
        else
          st.getD idx false || B.getD (idx - n * n) false
    else
      st
  let st := iterUnary step init G (G.1 * G.1)
  (List.range (G.1 * G.1)).map fun m ↦ st.getD (G.1 * G.1 + m) false

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.orientComparabilityBits`. -/
lemma orientComparabilityBits_def (G : FinGraph) :
    orientComparabilityBits G =
      (let init : FinGraph → List Bool :=
         fun H ↦ encodeFinGraph H ++ List.replicate (H.1 * H.1) false
       let step : (FinGraph × ℕ) × List Bool → List Bool := fun q ↦
         let H := q.1.1
         let k := q.1.2
         let st := q.2
         let n := H.1
         if st.getD k false then
           let B := implicationClassBits n st (k / n) (k % n)
           (List.range (2 * (n * n))).map fun idx ↦
             if idx < n * n then
               st.getD idx false && !(B.getD idx false) &&
                 !(B.getD ((idx % n) * n + idx / n) false)
             else
               st.getD idx false || B.getD (idx - n * n) false
         else
           st
       let st := iterUnary step init G (G.1 * G.1)
       (List.range (G.1 * G.1)).map fun m ↦ st.getD (G.1 * G.1 + m) false) := rfl

/-- `orientComparabilityBits G` has length `G.1 * G.1`. -/
@[simp, grind =]
lemma length_orientComparabilityBits (G : FinGraph) :
    (orientComparabilityBits G).length = G.1 * G.1 := by
  simp [orientComparabilityBits_def]

private def orientStep2 (q : (FinGraph × ℕ) × List Bool) : List Bool :=
  let G := q.1.1
  let k := q.1.2
  let st := q.2
  let n := G.1
  if st.getD k false then
    let B := implicationClassBits n st (k / n) (k % n)
    (List.range (2 * (n * n))).map fun idx ↦
      if idx < n * n then
        st.getD idx false && !(B.getD idx false) && !(B.getD ((idx % n) * n + idx / n) false)
      else
        st.getD idx false || B.getD (idx - n * n) false
  else
    st

private lemma orientComparabilityBits_eq_priv (G : FinGraph) :
    orientComparabilityBits G =
      (List.range (G.1 * G.1)).map fun m ↦
        (iterUnary orientStep2 orientInit G (G.1 * G.1)).getD (G.1 * G.1 + m) false := rfl

private lemma length_iterUnary_orientStep2 (G : FinGraph) (t : ℕ) :
    (iterUnary orientStep2 orientInit G t).length = 2 * (G.1 * G.1) := by
  induction t with
  | zero =>
    simp only [iterUnary_zero, orientInit, List.length_append, length_encodeFinGraph,
      List.length_replicate]
    omega
  | succ t ih =>
    rw [iterUnary_succ]
    dsimp only [orientStep2]
    split_ifs
    · simp
    · exact ih

/-- `orientComparabilityBits` is computable in polynomial time under `encodeFinGraph`. -/
theorem computableInPolyTime_orientComparabilityBits :
    ComputableInPolyTime encodeFinGraph id orientComparabilityBits := by
  let encS := encodeProdList (encodeProdList encodeFinGraph unaryUnit) (id : List Bool → List Bool)
  let encI := encodeProdList encS unaryUnit
  have hGbits : ComputableInPolyTime encodeFinGraph id encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hnnG : ComputableInPolyTime encodeFinGraph unaryUnit (fun G ↦ G.1 * G.1) :=
    (computableInPolyTime_length encodeFinGraph).of_eq length_encodeFinGraph
  have hinit : ComputableInPolyTime encodeFinGraph id orientInit :=
    (hGbits.prodMk ((hnnG.prodMk (pconst false)).comp computableInPolyTime_list_replicate)).comp
      computableInPolyTime_list_append
  have hGS : ComputableInPolyTime encS encodeFinGraph (fun q ↦ q.1.1) := pfst.comp pfst
  have hkS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hstS : ComputableInPolyTime encS id (fun q ↦ q.2) := psnd
  have hnS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1) :=
    hGS.comp computableInPolyTime_finGraph_numVertices
  have hnnS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1 * q.1.1.1) :=
    hGS.comp hnnG
  have hB : ComputableInPolyTime encS id
      (fun q ↦ implicationClassBits q.1.1.1 q.2 (q.1.2 / q.1.1.1) (q.1.2 % q.1.1.1)) :=
    (((hnS.prodMk hstS).prodMk ((pdiv hkS hnS).prodMk (pmod hkS hnS))).comp
      computableInPolyTime_implicationClassBits)
  have hstI : ComputableInPolyTime encI id (fun r ↦ r.1.2) := pfst.comp hstS
  have hBI : ComputableInPolyTime encI id
      (fun r ↦ implicationClassBits r.1.1.1.1 r.1.2 (r.1.1.2 / r.1.1.1.1) (r.1.1.2 % r.1.1.1.1)) :=
    pfst.comp hB
  have hidxI : ComputableInPolyTime encI unaryUnit (fun r ↦ r.2) := psnd
  have hnI : ComputableInPolyTime encI unaryUnit (fun r ↦ r.1.1.1.1) := pfst.comp hnS
  have hnnI : ComputableInPolyTime encI unaryUnit (fun r ↦ r.1.1.1.1 * r.1.1.1.1) := pfst.comp hnnS
  have hupd :=
    (pmul (pconst 2) hnnS).build_bool_list
      (ComputableInPolyTime.ite (plt hidxI hnnI)
        (((pgetD hstI hidxI).and (pgetD hBI hidxI).not).and
          (pgetD hBI (padd (pmul (pmod hidxI hnI) hnI) (pdiv hidxI hnI))).not)
        ((pgetD hstI hidxI).or (pgetD hBI (psub hidxI hnnI))))
  have hstep : ComputableInPolyTime encS id orientStep2 :=
    (ComputableInPolyTime.ite (pgetD hstS hkS) hupd hstS).of_eq fun q ↦ by
      dsimp only [orientStep2]
      cases h : q.2.getD q.1.2 false
      · rfl
      · simp only [↓reduceIte]
        congr 1; funext i
        by_cases hi : i < q.1.1.1 * q.1.1.1 <;> simp [hi]
  have hiter := hnnG.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X) fun G j _ ↦ by
    rw [length_iterUnary_orientStep2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_encodeFinGraph]
  have hres := hnnG.build_bool_list
    (pgetD (pfst.comp hiter) (padd (pfst.comp hnnG) psnd))
  exact hres.of_eq fun _ ↦ rfl

private lemma isTransitiveOrientation_congr {V : Type*} {G : SimpleGraph V} {F₁ F₂ : V → V → Prop}
    (h : ∀ u v, F₁ u v ↔ F₂ u v) (hF : IsTransitiveOrientation G F₁) :
    IsTransitiveOrientation G F₂ :=
  ⟨fun u v h2 ↦ mt (h v u).mpr (hF.1 u v ((h u v).mpr h2)),
   fun u v w h21 h22 ↦ (h u w).mp (hF.2.1 u v w ((h u v).mpr h21) ((h v w).mpr h22)),
   fun u v ↦ (hF.2.2 u v).trans (or_congr (h u v) (h v u))⟩

/-- **Correctness of greedy bit-matrix orientation**: whenever `G.2` is a comparability graph,
`orientComparabilityBits G` decodes to a genuine transitive orientation of `G.2`. -/
theorem orientComparabilityBits_isTransitiveOrientation (G : FinGraph)
    (hG : G.2.IsComparabilityGraph) :
    IsTransitiveOrientation G.2
      (fun u v : Fin G.1 ↦
        (orientComparabilityBits G).getD (u.val * G.1 + v.val) false = true) := by
  let st (t : ℕ) : List Bool := iterUnary orientStep2 orientInit G t
  let Inv (t : ℕ) : Prop :=
    ∃ H : SimpleGraph (Fin G.1),
      (∀ i j : Fin G.1, H.Adj i j ↔ (st t).getD (i.val * G.1 + j.val) false = true) ∧
      H.IsComparabilityGraph ∧
      (∀ Frem : Fin G.1 → Fin G.1 → Prop, IsTransitiveOrientation H Frem →
        IsTransitiveOrientation G.2
          (fun u v ↦ Frem u v ∨ (st t).getD (G.1 * G.1 + u.val * G.1 + v.val) false = true)) ∧
      (∀ m < t, (st t).getD m false = false)
  have hInv : ∀ t ≤ G.1 * G.1, Inv t := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨G.2, fun i j ↦ ?_, hG, fun Frem hFrem ↦ ?_, fun m hm ↦ (Nat.not_lt_zero _ hm).elim⟩
      · have hij : i.val * G.1 + j.val < (encodeFinGraph G).length := by
          rw [length_encodeFinGraph]; nlinarith [i.isLt, j.isLt]
        have hget : (st 0).getD (i.val * G.1 + j.val) false =
            (encodeFinGraph G).getD (i.val * G.1 + j.val) false := by
          dsimp only [st]
          rw [iterUnary_zero]
          dsimp only [orientInit]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hij]
        rw [hget]
        exact (getD_encodeFinGraph_iff G i j).symm
      · have hrep : ∀ u v : Fin G.1,
            (st 0).getD (G.1 * G.1 + u.val * G.1 + v.val) false = false := fun u v ↦ by
          have hle : (encodeFinGraph G).length ≤ G.1 * G.1 + u.val * G.1 + v.val := by
            rw [length_encodeFinGraph]; omega
          have hidx : G.1 * G.1 + u.val * G.1 + v.val - (encodeFinGraph G).length =
              u.val * G.1 + v.val := by
            rw [length_encodeFinGraph]; omega
          have hlt : u.val * G.1 + v.val < G.1 * G.1 := by nlinarith [u.isLt, v.isLt]
          dsimp only [st]
          rw [iterUnary_zero]
          dsimp only [orientInit]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hidx,
            List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Option.getD_some]
        exact isTransitiveOrientation_congr (fun u v ↦ by
          rw [hrep u v]; simp) hFrem
    | succ t ih =>
      obtain ⟨H, hH_adj, hH_comp, hH_ext, hH_pref⟩ := ih (by omega)
      have ht_lt : t < G.1 * G.1 := by omega
      have hpos : 0 < G.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ht_lt
      by_cases hbit : (st t).getD t false = false
      · have hst_eq : st (t + 1) = st t := by
          dsimp only [st]
          rw [iterUnary_succ]
          dsimp only [orientStep2]
          change (if (st t).getD t false = true then _ else st t) = st t
          rw [hbit]
          rfl
        refine ⟨H, fun i j ↦ ?_, hH_comp, fun Frem hFrem ↦ ?_, fun m hm ↦ ?_⟩
        · rw [hst_eq]; exact hH_adj i j
        · rw [hst_eq]; exact hH_ext Frem hFrem
        · rw [hst_eq]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hH_pref m hlt
          · exact hbit
      · have hbt : (st t).getD t false = true := Bool.eq_true_of_not_eq_false hbit
        let u₀ : Fin G.1 := ⟨t / G.1, Nat.div_lt_of_lt_mul ht_lt⟩
        let v₀ : Fin G.1 := ⟨t % G.1, Nat.mod_lt t hpos⟩
        have hmul_t : u₀.val * G.1 + v₀.val = t := div_add_mod_eq G.1 t
        have Huv₀ : H.Adj u₀ v₀ := (hH_adj u₀ v₀).mpr (by rwa [hmul_t])
        obtain ⟨F₀, hF₀⟩ := isComparabilityGraph_iff_exists_isTransitiveOrientation.mp hH_comp
        have hF_exists :
            ∃ F : Fin G.1 → Fin G.1 → Prop, IsTransitiveOrientation H F ∧ F u₀ v₀ := by
          rcases (hF₀.adj_iff u₀ v₀).mp Huv₀ with h | h
          · exact ⟨F₀, hF₀, h⟩
          · exact ⟨fun a b ↦ F₀ b a, hF₀.flip, h⟩
        obtain ⟨F, hF, hFuv⟩ := hF_exists
        let B := ImplicationClass H (u₀, v₀)
        let Bbits := implicationClassBits G.1 (st t) u₀.val v₀.val
        have hB : ∀ p q : Fin G.1, Bbits.getD (p.val * G.1 + q.val) false = true ↔ (p, q) ∈ B :=
          fun p q ↦ getD_implicationClassBits_iff (fun i j ↦ (hH_adj i j).symm) u₀ v₀ p q
        have hB_false : ∀ p q : Fin G.1, Bbits.getD (p.val * G.1 + q.val) false = false ↔
            (p, q) ∉ B :=
          fun p q ↦ by rw [← Bool.not_eq_true, not_iff_not]; exact hB p q
        have hst_succ : st (t + 1) = (List.range (2 * (G.1 * G.1))).map fun idx ↦
            if idx < G.1 * G.1 then
              (st t).getD idx false && !(Bbits.getD idx false) &&
                !(Bbits.getD ((idx % G.1) * G.1 + idx / G.1) false)
            else
              (st t).getD idx false || Bbits.getD (idx - G.1 * G.1) false := by
          dsimp only [st]
          rw [iterUnary_succ]
          dsimp only [orientStep2]
          change (if (st t).getD t false = true then _ else _) = _
          rw [hbt]
          rfl
        refine ⟨remGraph H B, fun i j ↦ ?_, isComparabilityGraph_remGraph hF hFuv,
            fun Frem hFrem ↦ ?_, fun m hm ↦ ?_⟩
        · have hij_lt : i.val * G.1 + j.val < G.1 * G.1 := by nlinarith [i.isLt, j.isLt]
          have hij_2 : i.val * G.1 + j.val < 2 * (G.1 * G.1) := by omega
          rw [hst_succ, getD_map_range _ hij_2]
          simp only [hij_lt, ↓reduceIte, mul_add_mod_eq j.isLt, mul_add_div_eq hpos j.isLt,
            Bool.and_eq_true, Bool.not_eq_true', remGraph_adj, hH_adj i j, hB_false i j,
            hB_false j i, and_assoc]
        · have hext := hH_ext (fun x y ↦ Frem x y ∨ (x, y) ∈ B)
            (isTransitiveOrientation_union_implicationClass hF hFuv hFrem)
          refine isTransitiveOrientation_congr (fun x y ↦ ?_) hext
          have hxy_lt : x.val * G.1 + y.val < G.1 * G.1 := by nlinarith [x.isLt, y.isLt]
          have hidx_lt : G.1 * G.1 + x.val * G.1 + y.val < 2 * (G.1 * G.1) := by omega
          have hnot : ¬ (G.1 * G.1 + x.val * G.1 + y.val < G.1 * G.1) := by omega
          have hsub : G.1 * G.1 + x.val * G.1 + y.val - G.1 * G.1 = x.val * G.1 + y.val := by omega
          rw [hst_succ, getD_map_range _ hidx_lt]
          simp only [hnot, ↓reduceIte, hsub, Bool.or_eq_true, hB x y]
          tauto
        · have hm_lt : m < G.1 * G.1 := by omega
          have hm_2 : m < 2 * (G.1 * G.1) := by omega
          rw [hst_succ, getD_map_range _ hm_2]
          simp only [hm_lt, ↓reduceIte, Bool.and_eq_false_iff, Bool.not_eq_false']
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · left; left; exact hH_pref m hlt
          · left; right; rw [← hmul_t]; exact (hB u₀ v₀).mpr (implicationClass_self H (u₀, v₀))
  obtain ⟨H, hH_adj, _, hH_ext, hH_pref⟩ := hInv (G.1 * G.1) le_rfl
  have hH_bot : H = ⊥ := by
    ext i j
    simp only [bot_adj, iff_false]
    rw [hH_adj i j, hH_pref (i.val * G.1 + j.val) (by nlinarith [i.isLt, j.isLt])]
    decide
  have hbot : IsTransitiveOrientation H (fun _ _ ↦ False) := by
    rw [hH_bot]; exact bot_isTransitiveOrientation (Fin G.1)
  refine isTransitiveOrientation_congr (fun u v ↦ ?_) (hH_ext _ hbot)
  have huv_lt : u.val * G.1 + v.val < G.1 * G.1 := by nlinarith [u.isLt, v.isLt]
  rw [orientComparabilityBits_eq_priv]
  simp only [false_or, getD_map_range _ huv_lt, ← add_assoc, st]

/-! ### Section 4: Complement Graph and Fishburn Endpoints in Polynomial Time -/

/-- The complement graph constructor on `SimpleGraph.FinGraph`. -/
@[expose]
def complFinGraphBits (G : FinGraph) : FinGraph := ⟨G.1, G.2ᶜ⟩

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.complFinGraphBits`. -/
lemma complFinGraphBits_def (G : FinGraph) : complFinGraphBits G = ⟨G.1, G.2ᶜ⟩ := rfl

/-- `complFinGraphBits` is computable in polynomial time under `encodeFinGraph`. -/
theorem computableInPolyTime_complFinGraphBits :
    ComputableInPolyTime encodeFinGraph encodeFinGraph complFinGraphBits := by
  let enc := encodeProdList encodeFinGraph unaryUnit
  have hGbits : ComputableInPolyTime enc id (fun p : FinGraph × ℕ ↦ encodeFinGraph p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime enc unaryUnit (fun p : FinGraph × ℕ ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraph_numVertices
  have hk : ComputableInPolyTime enc unaryUnit (fun p : FinGraph × ℕ ↦ p.2) := psnd
  have hentry := (peq (pdiv hk hn) (pmod hk hn)).not.and (pgetD hGbits hk).not
  refine ofEncodeEq ((computableInPolyTime_length encodeFinGraph).build_bool_list hentry)
    fun G ↦ ?_
  rcases G with ⟨n, Gadj⟩
  rw [complFinGraphBits_def]
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  have hk_nn : k < n * n := by simpa [length_encodeFinGraph] using hk1
  have hposG : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk_nn
  let u : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk_nn⟩
  let v : Fin n := ⟨k % n, Nat.mod_lt k hposG⟩
  have hmul : u.val * n + v.val = k := div_add_mod_eq n k
  have hgetC := getD_encodeFinGraph_eq_decide ⟨n, Gadjᶜ⟩ u v
  have hgetG := getD_encodeFinGraph_eq_decide ⟨n, Gadj⟩ u v
  dsimp only at hgetC hgetG
  rw [hmul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
    Option.getD_some] at hgetC
  have hkG : k < (encodeFinGraph ⟨n, Gadj⟩).length := by rw [length_encodeFinGraph]; exact hk_nn
  rw [hmul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkG,
    Option.getD_some] at hgetG
  rw [hgetC]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  let _ := Classical.decRel Gadjᶜ.Adj
  let _ := Classical.decRel Gadj.Adj
  simp only [decide_eq_true_eq, compl_adj, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff, u, v,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkG,
    Option.getD_some, hgetG]

private def polyFishburnLeft (p : (List Bool × ℕ) × ℕ) : ℕ :=
  ((List.range p.1.2).filter (fun z ↦ p.1.1.getD (z * p.1.2 + p.2) false)).length

private def polyFishburnRight (p : (List Bool × ℕ) × ℕ) : ℕ :=
  ((List.range (p.1.2 + 1)).filter (fun t ↦
    (List.range p.1.2).all (fun y ↦
      !(p.1.1.getD (p.2 * p.1.2 + y) false) ||
        decide (t < polyFishburnLeft ((p.1.1, p.1.2), y))))).length

private lemma computableInPolyTime_polyFishburnLeft :
    ComputableInPolyTime (encodeProdList (encodeProdList id unaryUnit) unaryUnit) unaryUnit
      polyFishburnLeft := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  let encZ := encodeProdList enc unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p : (List Bool × ℕ) × ℕ ↦ p.1.2) :=
    pfst.comp psnd
  have hM : ComputableInPolyTime encZ id (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hnZ : ComputableInPolyTime encZ unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp hn
  have hxZ : ComputableInPolyTime encZ unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hzZ : ComputableInPolyTime encZ unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  exact (hn.count_lt (pgetD hM (padd (pmul hzZ hnZ) hxZ))).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_polyFishburnRight :
    ComputableInPolyTime (encodeProdList (encodeProdList id unaryUnit) unaryUnit) unaryUnit
      polyFishburnRight := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  let encT := encodeProdList enc unaryUnit
  let encY := encodeProdList encT unaryUnit
  have hn1 : ComputableInPolyTime enc unaryUnit (fun p : (List Bool × ℕ) × ℕ ↦ p.1.2 + 1) :=
    (pfst.comp psnd).comp computableInPolyTime_succ_unary
  have hnT : ComputableInPolyTime encT unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hMY : ComputableInPolyTime encY id (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp (pfst.comp pfst)
  have hnY : ComputableInPolyTime encY unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2) := pfst.comp hnT
  have hxY : ComputableInPolyTime encY unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have htY : ComputableInPolyTime encY unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hyY : ComputableInPolyTime encY unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hleftY : ComputableInPolyTime encY unaryUnit
      (fun q ↦ polyFishburnLeft ((q.1.1.1.1, q.1.1.1.2), q.2)) :=
    (((hMY.prodMk hnY).prodMk hyY).comp computableInPolyTime_polyFishburnLeft)
  have hall := hnT.forall_lt
    ((pgetD hMY (padd (pmul hxY hnY) hyY)).not.or (plt htY hleftY))
  exact (hn1.count_lt hall).of_eq fun _ ↦ rfl

/-- Canonical Fishburn left endpoint of vertex `x : ℕ` for `G : SimpleGraph.FinGraph`, computed
via `orientComparabilityBits (complFinGraphBits G)`. -/
@[expose]
noncomputable def intervalRepLeft (G : FinGraph) (x : ℕ) : ℕ :=
  ((List.range G.1).filter (fun z ↦
    (orientComparabilityBits (complFinGraphBits G)).getD (z * G.1 + x) false)).length

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.intervalRepLeft`. -/
lemma intervalRepLeft_def (G : FinGraph) (x : ℕ) :
    intervalRepLeft G x =
      ((List.range G.1).filter (fun z ↦
        (orientComparabilityBits (complFinGraphBits G)).getD (z * G.1 + x) false)).length := rfl

/-- Canonical Fishburn right endpoint of vertex `x : ℕ` for `G : SimpleGraph.FinGraph`, computed
via `orientComparabilityBits (complFinGraphBits G)`. -/
@[expose]
noncomputable def intervalRepRight (G : FinGraph) (x : ℕ) : ℕ :=
  let M := orientComparabilityBits (complFinGraphBits G)
  ((List.range (G.1 + 1)).filter (fun t ↦
    (List.range G.1).all (fun y ↦
      !(M.getD (x * G.1 + y) false) ||
        decide (t < ((List.range G.1).filter
          (fun z ↦ M.getD (z * G.1 + y) false)).length)))).length

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.intervalRepRight`. -/
lemma intervalRepRight_def (G : FinGraph) (x : ℕ) :
    intervalRepRight G x =
      (let M := orientComparabilityBits (complFinGraphBits G)
       ((List.range (G.1 + 1)).filter (fun t ↦
         (List.range G.1).all (fun y ↦
           !(M.getD (x * G.1 + y) false) ||
             decide (t < ((List.range G.1).filter
               (fun z ↦ M.getD (z * G.1 + y) false)).length)))).length) := rfl

private lemma computableInPolyTime_prepFishburn :
    ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit)
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      (fun p : FinGraph × ℕ ↦
        ((orientComparabilityBits (complFinGraphBits p.1), p.1.1), p.2)) :=
  ((pfst.comp (computableInPolyTime_complFinGraphBits.comp
      computableInPolyTime_orientComparabilityBits)).prodMk
    (pfst.comp computableInPolyTime_finGraph_numVertices)).prodMk psnd

/-- `intervalRepLeft` is computable in polynomial time on `FinGraph × ℕ`. -/
theorem computableInPolyTime_intervalRepLeft :
    ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit) unaryUnit
      (fun p ↦ intervalRepLeft p.1 p.2) :=
  (computableInPolyTime_prepFishburn.comp computableInPolyTime_polyFishburnLeft).of_eq
    fun _ ↦ rfl

/-- `intervalRepRight` is computable in polynomial time on `FinGraph × ℕ`. -/
theorem computableInPolyTime_intervalRepRight :
    ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit) unaryUnit
      (fun p ↦ intervalRepRight p.1 p.2) :=
  (computableInPolyTime_prepFishburn.comp computableInPolyTime_polyFishburnRight).of_eq
    fun _ ↦ rfl

private lemma intervalRepLeft_eq_fishburnLeft (G : FinGraph) (x : Fin G.1) :
    intervalRepLeft G x.val =
      fishburnLeft (fun u v : Fin G.1 ↦
        (orientComparabilityBits (complFinGraphBits G)).getD (u.val * G.1 + v.val) false) x := by
  rw [intervalRepLeft_def, fishburnLeft_def]
  congr 1
  exact List.filter_congr fun z hz ↦ by simp [List.mem_range.mp hz]

private lemma intervalRepRight_eq_fishburnRight (G : FinGraph) (x : Fin G.1) :
    intervalRepRight G x.val =
      fishburnRight (fun u v : Fin G.1 ↦
        (orientComparabilityBits (complFinGraphBits G)).getD (u.val * G.1 + v.val) false) x := by
  rw [intervalRepRight_def, fishburnRight_def]
  dsimp only
  congr 1
  refine List.filter_congr fun t _ ↦ Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true]
  refine forall₂_congr fun y hy ↦ ?_
  have hy_lt : y < G.1 := List.mem_range.mp hy
  simp only [hy_lt, ↓reduceDIte]
  rw [← intervalRepLeft_eq_fishburnLeft G ⟨y, hy_lt⟩, intervalRepLeft_def]

/-- **Polynomial-time Fishburn reconstruction correctness**: if `G : FinGraph` has a comparability
complement `G.2ᶜ` and no induced `4`-cycle, then `intervalRepLeft G` and `intervalRepRight G`
define a valid integer interval representation of `G.2`. -/
theorem intervalRep_correct (G : FinGraph) (hComp : G.2ᶜ.IsComparabilityGraph)
    (hC4 : ¬ Nonempty (cycleGraph 4 ↪g G.2)) :
    (∀ x : Fin G.1, intervalRepLeft G x.val < intervalRepRight G x.val) ∧
    (∀ x y : Fin G.1, G.2.Adj x y ↔
      x ≠ y ∧ intervalRepLeft G x.val < intervalRepRight G y.val ∧
        intervalRepLeft G y.val < intervalRepRight G x.val) := by
  rcases G with ⟨n, Gadj⟩
  dsimp only at hComp hC4 ⊢
  let F : Fin n → Fin n → Bool := fun u v ↦
    (orientComparabilityBits (complFinGraphBits ⟨n, Gadj⟩)).getD (u.val * n + v.val) false
  have hF : IsTransitiveOrientation Gadjᶜ (fun u v ↦ F u v = true) := by
    have h0 := orientComparabilityBits_isTransitiveOrientation ⟨n, Gadjᶜ⟩ hComp
    rwa [← complFinGraphBits_def ⟨n, Gadj⟩] at h0
  have hIO : IsIntervalOrder (fun u v ↦ F u v = true) :=
    isIntervalOrder_of_compl_isTransitiveOrientation_of_not_c4 hC4 hF
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [intervalRepLeft_eq_fishburnLeft, intervalRepRight_eq_fishburnRight]
    exact (fishburn_lt_right hIO x).1
  · rw [intervalRepLeft_eq_fishburnLeft, intervalRepRight_eq_fishburnRight,
      intervalRepLeft_eq_fishburnLeft, intervalRepRight_eq_fishburnRight]
    exact fishburn_adj_iff hIO hF x y

/-- Non-vacuity witness: `intervalRep_correct` applies nontrivially to `⟨4, pathGraph 4⟩`. -/
theorem intervalRep_correct_pathGraph_four :
    let G : FinGraph := ⟨4, pathGraph 4⟩
    (∀ x : Fin 4, intervalRepLeft G x.val < intervalRepRight G x.val) ∧
    (∀ x y : Fin 4, (pathGraph 4).Adj x y ↔
      x ≠ y ∧ intervalRepLeft G x.val < intervalRepRight G y.val ∧
        intervalRepLeft G y.val < intervalRepRight G x.val) :=
  intervalRep_correct ⟨4, pathGraph 4⟩ isComparabilityGraph_compl_pathGraph_four
    not_nonempty_cycleGraph_four_embedding_pathGraph_four

/-- The complement `Gᶜ` of every interval graph `G` is a comparability graph, oriented by strict
precedence `∀ x ∈ I u, ∀ y ∈ I v, x < y` of an order-connected real interval representation. -/
theorem IsIntervalGraph.isComparabilityGraph_compl {V : Type*} {G : SimpleGraph V}
    (hG : IsIntervalGraph G) : Gᶜ.IsComparabilityGraph := by
  obtain ⟨I, hI⟩ := hG
  refine isComparabilityGraph_iff_exists_isTransitiveOrientation.mpr
    ⟨fun u v ↦ ∀ x ∈ I u, ∀ y ∈ I v, x < y,
      ⟨fun u v huv hvu ↦ ?_, fun u v w huv hvw x hx z hz ↦ ?_, fun u v ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hI.nonempty u
    obtain ⟨y, hy⟩ := hI.nonempty v
    exact lt_asymm (huv x hx y hy) (hvu y hy x hx)
  · obtain ⟨y, hy⟩ := hI.nonempty v
    exact lt_trans (huv x hx y hy) (hvw y hy z hz)
  · rw [compl_adj]
    constructor
    · rintro ⟨hne, hna⟩
      have hdisj : ∀ x ∈ I u, ∀ y ∈ I v, x ≠ y := fun x hx y hy heq ↦
        hna ((hI.adj_iff hne).mpr ⟨x, hx, heq ▸ hy⟩)
      obtain ⟨x₀, hx₀⟩ := hI.nonempty u
      obtain ⟨y₀, hy₀⟩ := hI.nonempty v
      rcases lt_or_gt_of_ne (hdisj x₀ hx₀ y₀ hy₀) with hlt | hgt
      · refine Or.inl fun x hx y hy ↦ by_contra fun hge ↦ ?_
        have hyx : y < x := lt_of_le_of_ne (not_lt.mp hge) (hdisj x hx y hy).symm
        rcases le_or_gt y x₀ with hyx₀ | hx₀y
        · exact hna ((hI.adj_iff hne).mpr ⟨x₀, hx₀, (hI.ordConnected v).out hy hy₀ ⟨hyx₀, hlt.le⟩⟩)
        · exact hna ((hI.adj_iff hne).mpr ⟨y, (hI.ordConnected u).out hx₀ hx ⟨hx₀y.le, hyx.le⟩, hy⟩)
      · refine Or.inr fun y hy x hx ↦ by_contra fun hge ↦ ?_
        have hxy : x < y := lt_of_le_of_ne (not_lt.mp hge) (hdisj x hx y hy)
        rcases le_or_gt x y₀ with hxy₀ | hy₀x
        · exact hna ((hI.adj_iff hne).mpr ⟨y₀, (hI.ordConnected u).out hx hx₀ ⟨hxy₀, hgt.le⟩, hy₀⟩)
        · exact hna ((hI.adj_iff hne).mpr ⟨x, hx, (hI.ordConnected v).out hy₀ hy ⟨hy₀x.le, hxy.le⟩⟩)
    · rintro (huv | hvu)
      · refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
        · subst h
          obtain ⟨x, hx⟩ := hI.nonempty u
          exact lt_irrefl x (huv x hx x hx)
        · obtain ⟨x, hxu, hxv⟩ := hI.inter_nonempty_of_adj hadj
          exact lt_irrefl x (huv x hxu x hxv)
      · refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
        · subst h
          obtain ⟨x, hx⟩ := hI.nonempty u
          exact lt_irrefl x (hvu x hx x hx)
        · obtain ⟨x, hxu, hxv⟩ := hI.inter_nonempty_of_adj hadj
          exact lt_irrefl x (hvu x hxv x hxu)

/-- Every interval graph is free of induced `4`-cycles (`¬ Nonempty (cycleGraph 4 ↪g G)`). -/
theorem IsIntervalGraph.not_nonempty_cycleGraph_four_embedding {V : Type*} {G : SimpleGraph V}
    (hG : IsIntervalGraph G) : ¬ Nonempty (cycleGraph 4 ↪g G) := by
  rintro ⟨f⟩
  exact not_isIntervalGraph_cycleGraph_four (Embedding.isIntervalGraph f hG)

/-- For every finite interval graph `G : FinGraph` (`IsIntervalGraph G.2`), the polynomial-time
Fishburn endpoints `intervalRepLeft G` and `intervalRepRight G` reconstruct `G.2` as an
integer-endpoint open-interval graph. -/
theorem IsIntervalGraph.intervalRep_correct (G : FinGraph) (hG : IsIntervalGraph G.2) :
    (∀ x : Fin G.1, intervalRepLeft G x.val < intervalRepRight G x.val) ∧
    (∀ x y : Fin G.1, G.2.Adj x y ↔
      x ≠ y ∧ intervalRepLeft G x.val < intervalRepRight G y.val ∧
        intervalRepLeft G y.val < intervalRepRight G x.val) :=
  PaperLib.Combinatorics.IntervalGraph.intervalRep_correct G hG.isComparabilityGraph_compl
    hG.not_nonempty_cycleGraph_four_embedding

end PaperLib.Combinatorics.IntervalGraph
