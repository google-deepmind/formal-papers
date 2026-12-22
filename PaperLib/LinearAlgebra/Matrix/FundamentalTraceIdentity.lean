module

public import PaperLib.GroupTheory.Perm.FullCycle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Frobenius's Fundamental Trace Identity and Matrix Ring Homomorphisms

For $(d + 1)$ matrices $X_0, \dots, X_d \in M_d(R)$ over a commutative ring $R$, Frobenius's
*fundamental trace identity* asserts that the alternating sum over all permutations
$\sigma \in S_{d+1}$ of the products of traces of cyclic matrix products along the full cycle
decomposition of $\sigma$ vanishes identically:
\[
  \sum_{\sigma \in S_{d+1}} \mathrm{sign}(\sigma)
    \prod_{c = (i_1, \dots, i_k) \in \mathcal{C}(\sigma)} \mathrm{Tr}(X_{i_1} \cdots X_{i_k}) = 0,
\]
with no invertibility assumption on $d!$. More generally, for any finite index types $n$ and $I$,
expanding each cycle trace over closed index walks rewrites the alternating cycle-trace sum as
$\sum_{f : I \to n} \det\bigl((X_i)_{f(i), f(j)}\bigr)_{i, j \in I}$; whenever $|n| < |I|$, every
map $f : I \to n$ identifies two distinct elements of $I$ by the pigeonhole principle, creating two
equal columns and forcing every determinant summand to vanish. Conversely, when $I = n$, evaluating
at the diagonal matrix units $E_{i, i}$ isolates $(f, \sigma) = (\mathrm{id}, 1)$ and evaluates to
$1 \in R$, establishing sharpness of the degree bound $|n|$. We also show that every non-unital ring
homomorphism from $M_n(R)$ (with $n$ nontrivial) into a reduced semiring is identically zero.

## Main declarations

- `Matrix.trace_listProd_rotate`, `Matrix.trace_listProd_isRotated`, `Matrix.cycleTrace`:
  rotation-invariant trace $\mathrm{Tr}(\prod_{i \in c} X_i)$ of a matrix family
  $X : I \to M_n(R)$ along a cycle $c : \mathrm{Cycle}\,I$.
- `Matrix.prod_allCycles_cycleTrace`: combinatorial expansion
  $\prod_{c \in \sigma.\mathrm{allCycles}} \mathrm{cycleTrace}\,X\,c =
  \sum_{f : I \to n} \prod_{i : I} X_i(f(i), f(\sigma(i)))$.
- `Matrix.sum_sign_prod_allCycles_cycleTrace_eq_sum_det`: determinant expansion of the alternating
  cycle-trace sum over $\mathrm{Perm}(I)$.
- `Matrix.sum_sign_prod_allCycles_cycleTrace_eq_zero`: Frobenius's fundamental trace identity
  whenever `Fintype.card n < Fintype.card I`.
- `Matrix.sum_sign_prod_allCycles_cycleTrace_single_diag`: degree-sharpness evaluation equal to `1`
  on the diagonal matrix units `fun i : n ↦ Matrix.single i i 1`.
- `Matrix.nonUnitalRingHom_eq_zero`: vanishing of every non-unital ring homomorphism
  `Matrix n n R →ₙ+* B` when `Nontrivial n` and `IsReduced B`.

## References

* Darij Grinberg, *Compositions of $n$-homomorphisms*, arXiv:2604.13619 (2026) (source licensed
  under CC0 1.0).
-/

public section

namespace Matrix

section CycleTrace

variable {I n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

private lemma trace_listProd_rotate_one (L : List (Matrix n n R)) :
    (L.rotate 1).prod.trace = L.prod.trace := by
  cases L with
  | nil => rfl
  | cons M Ms =>
    rw [List.rotate_cons_succ, List.rotate_zero, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, List.prod_cons, Matrix.trace_mul_comm]

/-- The trace of the product of a list of matrices is invariant under cyclic rotation. -/
theorem trace_listProd_rotate (L : List (Matrix n n R)) (k : ℕ) :
    (L.rotate k).prod.trace = L.prod.trace := by
  induction k with
  | zero => simp
  | succ k ih => rw [← List.rotate_rotate, trace_listProd_rotate_one, ih]

/-- Rotationally equivalent lists of matrices have equal product traces. -/
theorem trace_listProd_isRotated {L₁ L₂ : List (Matrix n n R)} (h : L₁ ~r L₂) :
    L₁.prod.trace = L₂.prod.trace := by
  obtain ⟨k, rfl⟩ := h
  exact (trace_listProd_rotate L₁ k).symm

/-- Rotation-invariant trace of the cyclic product of `X : I → Matrix n n R` along `c : Cycle I`. -/
def cycleTrace (X : I → Matrix n n R) (c : Cycle I) : R :=
  Quot.liftOn c (fun l ↦ (l.map X).prod.trace) fun _ _ h ↦ trace_listProd_isRotated (h.map X)

theorem cycleTrace_def (X : I → Matrix n n R) (c : Cycle I) :
    cycleTrace X c =
      Quot.liftOn c (fun l ↦ (l.map X).prod.trace) fun _ _ h ↦ trace_listProd_isRotated (h.map X) :=
  by rfl

@[simp]
theorem cycleTrace_coe (X : I → Matrix n n R) (l : List I) :
    cycleTrace X (l : Cycle I) = (l.map X).prod.trace := by
  rfl

@[simp]
theorem cycleTrace_nil (X : I → Matrix n n R) :
    cycleTrace X Cycle.nil = (Fintype.card n : R) := by
  rw [← Cycle.coe_nil, cycleTrace_coe]
  simp

/-- Evaluating `cycleTrace` on a `1`-cycle `[i]` yields `(X i).trace`. -/
theorem cycleTrace_singleton (X : I → Matrix n n R) (i : I) :
    cycleTrace X (([i] : List I) : Cycle I) = (X i).trace := by
  simp

/-- `cycleTrace` pulls back along `Cycle.map`. -/
theorem cycleTrace_map {J : Type*} (g : J → I) (X : I → Matrix n n R) (c : Cycle J) :
    cycleTrace X (c.map g) = cycleTrace (X ∘ g) c := by
  induction c using Quot.inductionOn with | _ l
  simp

private lemma listOfFn_prod_apply :
    ∀ (m : ℕ) (Y : Fin (m + 1) → Matrix n n R) (u w : n),
      (List.ofFn Y).prod u w =
        ∑ z : Fin m → n,
          (∏ j : Fin m,
            Y j.castSucc (Fin.cons (α := fun _ ↦ n) u z j.castSucc)
              (Fin.cons (α := fun _ ↦ n) u z j.succ)) *
            Y (Fin.last m) (Fin.cons (α := fun _ ↦ n) u z (Fin.last m)) w
  | 0, Y, u, w => by
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Fintype.sum_unique,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  | k + 1, Y, u, w => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have hsum :
        (∑ x : n, Y 0 u x * (List.ofFn fun i ↦ Y i.succ).prod x w) =
          ∑ x : n, ∑ z' : Fin k → n,
            Y 0 u x *
              ((∏ j : Fin k,
                Y j.castSucc.succ (Fin.cons (α := fun _ ↦ n) x z' j.castSucc)
                  (Fin.cons (α := fun _ ↦ n) x z' j.succ)) *
                Y (Fin.last k).succ (Fin.cons (α := fun _ ↦ n) x z' (Fin.last k)) w) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [listOfFn_prod_apply k (fun i ↦ Y i.succ) x w, Finset.mul_sum]
    refine hsum.trans ((Fintype.sum_prod_type fun p : n × (Fin k → n) ↦
      Y 0 u p.1 *
        ((∏ j : Fin k,
          Y j.castSucc.succ (Fin.cons (α := fun _ ↦ n) p.1 p.2 j.castSucc)
            (Fin.cons (α := fun _ ↦ n) p.1 p.2 j.succ)) *
          Y (Fin.last k).succ (Fin.cons (α := fun _ ↦ n) p.1 p.2 (Fin.last k)) w)).symm.trans ?_)
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ n) _ _ fun p ↦ ?_
    rcases p with ⟨x, z'⟩
    let z : Fin (k + 1) → n := Fin.cons (α := fun _ ↦ n) x z'
    change Y 0 u x *
        ((∏ j : Fin k,
          Y j.castSucc.succ (Fin.cons (α := fun _ ↦ n) x z' j.castSucc)
            (Fin.cons (α := fun _ ↦ n) x z' j.succ)) *
          Y (Fin.last k).succ (Fin.cons (α := fun _ ↦ n) x z' (Fin.last k)) w) =
      (∏ j : Fin (k + 1),
        Y j.castSucc (Fin.cons (α := fun _ ↦ n) u z j.castSucc)
          (Fin.cons (α := fun _ ↦ n) u z j.succ)) *
        Y (Fin.last (k + 1)) (Fin.cons (α := fun _ ↦ n) u z (Fin.last (k + 1))) w
    rw [Fin.prod_univ_succ]
    have h0_r : Fin.cons (α := fun _ ↦ n) u z (0 : Fin (k + 1)).succ = x := by
      change z 0 = x; rfl
    have hstep_prod :
        (∏ j : Fin k,
          Y j.succ.castSucc (Fin.cons (α := fun _ ↦ n) u z j.succ.castSucc)
            (Fin.cons (α := fun _ ↦ n) u z j.succ.succ)) =
        ∏ j : Fin k,
          Y j.castSucc.succ (Fin.cons (α := fun _ ↦ n) x z' j.castSucc)
            (Fin.cons (α := fun _ ↦ n) x z' j.succ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjc : (j.succ : Fin (k + 1)).castSucc = j.castSucc.succ := by
        ext; simp [Fin.val_castSucc]
      rw [hjc, Fin.cons_succ, Fin.cons_succ]
    have hlast : Fin.cons (α := fun _ ↦ n) u z (Fin.last (k + 1)) =
        Fin.cons (α := fun _ ↦ n) x z' (Fin.last k) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl, Fin.cons_zero, h0_r, hstep_prod, hlast,
      ← Fin.succ_last, mul_assoc]

private lemma listOfFn_prod_trace (m : ℕ) (Y : Fin (m + 1) → Matrix n n R) :
    (List.ofFn Y).prod.trace =
      ∑ v : Fin (m + 1) → n,
        (∏ j : Fin m, Y j.castSucc (v j.castSucc) (v j.succ)) *
          Y (Fin.last m) (v (Fin.last m)) (v 0) := by
  have htr : (List.ofFn Y).prod.trace = ∑ u : n, (List.ofFn Y).prod u u := rfl
  have hsum :
      (∑ u : n, (List.ofFn Y).prod u u) =
        ∑ u : n, ∑ z : Fin m → n,
          (∏ j : Fin m,
            Y j.castSucc (Fin.cons (α := fun _ ↦ n) u z j.castSucc)
              (Fin.cons (α := fun _ ↦ n) u z j.succ)) *
            Y (Fin.last m) (Fin.cons (α := fun _ ↦ n) u z (Fin.last m)) u :=
    Finset.sum_congr rfl fun u _ ↦ listOfFn_prod_apply m Y u u
  refine htr.trans (hsum.trans ((Fintype.sum_prod_type fun p : n × (Fin m → n) ↦
    (∏ j : Fin m,
      Y j.castSucc (Fin.cons (α := fun _ ↦ n) p.1 p.2 j.castSucc)
        (Fin.cons (α := fun _ ↦ n) p.1 p.2 j.succ)) *
      Y (Fin.last m) (Fin.cons (α := fun _ ↦ n) p.1 p.2 (Fin.last m)) p.1).symm.trans ?_))
  exact Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ n) _ _ fun _ ↦ rfl

private lemma mem_cycle_apply_of_mem_allCycles [Fintype I] [DecidableEq I]
    {σ : Equiv.Perm I} {c : Cycle I} (hc : c ∈ σ.allCycles) {y : I} (hy : y ∈ c) :
    σ y ∈ c := by
  obtain ⟨x, rfl⟩ := Equiv.Perm.mem_allCycles_iff.mp hc
  rw [Equiv.Perm.mem_fullCycleOf_iff] at hy ⊢
  exact Equiv.Perm.sameCycle_apply_right.mpr hy

private lemma cycleTrace_of_mem_allCycles [Fintype I] [DecidableEq I]
    (X : I → Matrix n n R) {σ : Equiv.Perm I} {c : Cycle I} (hc : c ∈ σ.allCycles) :
    cycleTrace X c =
      ∑ g : { y : I // y ∈ c } → n,
        ∏ y : { y : I // y ∈ c },
          X y.val (g y) (g ⟨σ y.val, mem_cycle_apply_of_mem_allCycles hc y.property⟩) := by
  obtain ⟨m, e, hc_eq, hstep, hwrap⟩ := σ.exists_finEquiv_of_mem_allCycles hc
  have hct : cycleTrace X c =
      cycleTrace X ((List.ofFn fun j : Fin (m + 1) ↦ (e j).val) : Cycle I) :=
    congrArg (cycleTrace X) hc_eq
  rw [hct, cycleTrace_coe, List.map_ofFn, listOfFn_prod_trace]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl n))
    (fun v : Fin (m + 1) → n ↦
      (∏ j : Fin m, (X ∘ fun j : Fin (m + 1) ↦ (e j).val) j.castSucc (v j.castSucc) (v j.succ)) *
        (X ∘ fun j : Fin (m + 1) ↦ (e j).val) (Fin.last m) (v (Fin.last m)) (v 0))
    (fun g : { y : I // y ∈ c } → n ↦
      ∏ y : { y : I // y ∈ c },
        X y.val (g y) (g ⟨σ y.val, mem_cycle_apply_of_mem_allCycles hc y.property⟩))
    fun v ↦ ?_
  let g : { y : I // y ∈ c } → n := Equiv.arrowCongr e (Equiv.refl n) v
  have hv : ∀ j : Fin (m + 1), v j = g (e j) := fun j ↦ by simp [g]
  let F : { y : I // y ∈ c } → R := fun y ↦
    X y.val (g y) (g ⟨σ y.val, mem_cycle_apply_of_mem_allCycles hc y.property⟩)
  have hprod_e : ∏ y : { y : I // y ∈ c }, F y = ∏ j : Fin (m + 1), F (e j) :=
    (Fintype.prod_equiv e (fun j ↦ F (e j)) F fun _ ↦ rfl).symm
  rw [hprod_e, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hstep_sub :
        (⟨σ (e j.castSucc).val, mem_cycle_apply_of_mem_allCycles hc (e j.castSucc).property⟩ :
          { y : I // y ∈ c }) = e j.succ := Subtype.ext (hstep j)
    simp only [F, hv, hstep_sub, Function.comp_apply]
  · have hwrap_sub :
        (⟨σ (e (Fin.last m)).val, mem_cycle_apply_of_mem_allCycles hc (e (Fin.last m)).property⟩ :
          { y : I // y ∈ c }) = e 0 := Subtype.ext hwrap
    simp only [F, hv, hwrap_sub, Function.comp_apply]

private def cycleElemEquiv [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) :
    (Σ c : σ.allCycles, { y : I // y ∈ c.val }) ≃ I where
  toFun p := p.2.val
  invFun i := ⟨⟨σ.fullCycleOf i, σ.fullCycleOf_mem_allCycles i⟩,
    ⟨i, Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl⟩⟩
  left_inv p := by
    rcases p with ⟨⟨c, hc⟩, ⟨y, hy⟩⟩
    have hceq : σ.fullCycleOf y = c :=
      (σ.existsUnique_mem_allCycles y).unique
        ⟨σ.fullCycleOf_mem_allCycles y,
          Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl⟩
        ⟨hc, hy⟩
    refine Sigma.ext (Subtype.ext hceq) ?_
    subst hceq
    rfl
  right_inv _ := rfl

/-- Product of cycle traces over all cycles of `σ : Equiv.Perm I` expanded as a sum over index
assignments `f : I → n`. -/
theorem prod_allCycles_cycleTrace [Fintype I] [DecidableEq I]
    (X : I → Matrix n n R) (σ : Equiv.Perm I) :
    ∏ c ∈ σ.allCycles, cycleTrace X c = ∑ f : I → n, ∏ i : I, X i (f i) (f (σ i)) := by
  rw [← Finset.prod_attach σ.allCycles (cycleTrace X)]
  have hfac : ∀ c : σ.allCycles,
      cycleTrace X c.val =
        ∑ g : { y : I // y ∈ c.val } → n,
          ∏ y : { y : I // y ∈ c.val },
            X y.val (g y) (g ⟨σ y.val, mem_cycle_apply_of_mem_allCycles c.property y.property⟩) :=
    fun c ↦ cycleTrace_of_mem_allCycles X c.property
  simp_rw [hfac]
  change (∏ c : σ.allCycles, ∑ g : { y : I // y ∈ c.val } → n, _) = _
  rw [Fintype.prod_sum]
  let eFn : (∀ c : σ.allCycles, { y : I // y ∈ c.val } → n) ≃ (I → n) :=
    { toFun := fun G i ↦ G ⟨σ.fullCycleOf i, σ.fullCycleOf_mem_allCycles i⟩
        ⟨i, Equiv.Perm.mem_fullCycleOf_iff.mpr Equiv.Perm.SameCycle.rfl⟩
      invFun := fun f _ y ↦ f y.val
      left_inv := fun G ↦ by
        ext c y
        have hp := (cycleElemEquiv σ).left_inv ⟨c, y⟩
        exact congrArg (fun p : (Σ d : σ.allCycles, { z : I // z ∈ d.val }) ↦ G p.1 p.2) hp
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv eFn _ _ fun G ↦ ?_
  let f : I → n := eFn G
  have hGf : ∀ (c : σ.allCycles) (y : { y : I // y ∈ c.val }), G c y = f y.val := fun c y ↦ by
    have hp := (cycleElemEquiv σ).left_inv ⟨c, y⟩
    exact (congrArg (fun p : (Σ d : σ.allCycles, { z : I // z ∈ d.val }) ↦ G p.1 p.2) hp).symm
  simp_rw [hGf]
  have hsig :
      (∏ c : σ.allCycles, ∏ y : { y : I // y ∈ c.val }, X y.val (f y.val) (f (σ y.val))) =
        ∏ p : (Σ c : σ.allCycles, { y : I // y ∈ c.val }), X p.2.val (f p.2.val) (f (σ p.2.val)) :=
    (Fintype.prod_sigma (f := fun p : (Σ c : σ.allCycles, { y : I // y ∈ c.val }) ↦
      X p.2.val (f p.2.val) (f (σ p.2.val)))).symm
  rw [hsig]
  exact Fintype.prod_equiv (cycleElemEquiv σ) _ _ fun _ ↦ rfl

end CycleTrace

section FundamentalIdentity

variable {I n R : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] [CommRing R]

/-- The alternating sum over `σ : Equiv.Perm I` of the product of cycle traces of `X` equals the
sum over `f : I → n` of $\det((X_i)_{f(i), f(j)})_{i, j \in I}$. -/
theorem sum_sign_prod_allCycles_cycleTrace_eq_sum_det (X : I → Matrix n n R) :
    (∑ σ : Equiv.Perm I,
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ c ∈ σ.allCycles, cycleTrace X c) =
      ∑ f : I → n, (Matrix.of fun i j : I ↦ X i (f i) (f j)).det := by
  simp_rw [prod_allCycles_cycleTrace X, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp

/-- **Frobenius's Fundamental Trace Identity**: whenever `Fintype.card n < Fintype.card I`, the
alternating sum over `σ : Equiv.Perm I` of $\prod_{c \in \sigma.\mathrm{allCycles}}
\mathrm{Tr}(\prod_{i \in c} X_i)$ vanishes for every family `X : I → Matrix n n R` over any
commutative ring `R`. -/
theorem sum_sign_prod_allCycles_cycleTrace_eq_zero (hcard : Fintype.card n < Fintype.card I)
    (X : I → Matrix n n R) :
    (∑ σ : Equiv.Perm I,
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ c ∈ σ.allCycles, cycleTrace X c) = 0 := by
  rw [sum_sign_prod_allCycles_cycleTrace_eq_sum_det]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  obtain ⟨p, q, hpq_ne, hfpq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  exact Matrix.det_zero_of_column_eq hpq_ne fun i ↦ by simp [hfpq]

end FundamentalIdentity

/-- Degree sharpness of Frobenius's fundamental trace identity: at `I = n`, evaluating the
alternating cycle-trace sum on the diagonal matrix units `fun i : n ↦ Matrix.single i i 1` yields
`1`. -/
theorem sum_sign_prod_allCycles_cycleTrace_single_diag (n R : Type*) [Fintype n] [DecidableEq n]
    [CommRing R] :
    (∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ c ∈ σ.allCycles, cycleTrace (fun i : n ↦ Matrix.single i i (1 : R)) c) = 1 := by
  simp_rw [prod_allCycles_cycleTrace]
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.sum_eq_single (id : n → n)]
    · simp
    · intro f _ hf
      have hex : ∃ i : n, f i ≠ i := by
        by_contra hall
        push Not at hall
        exact hf (funext hall)
      obtain ⟨i, hfi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.single, hfi.symm])
    · intro h
      exact absurd (Finset.mem_univ id) h
  · intro σ _ hσ
    suffices ∑ f : n → n, ∏ i : n, Matrix.single i i (1 : R) (f i) (f (σ i)) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    by_cases hf : ∀ i : n, f i = i
    · have hex : ∃ i : n, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i, hσi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hf i, hf (σ i)]
      simp [Matrix.single, hσi.symm]
    · push Not at hf
      obtain ⟨i, hfi⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.single, hfi.symm])
  · intro h
    exact absurd (Finset.mem_univ 1) h

section NonUnitalRingHom

/-- Every non-unital ring homomorphism from `Matrix n n R` (with `Nontrivial n`) to a reduced
semiring `B` is identically zero. -/
theorem nonUnitalRingHom_eq_zero {n R B : Type*} [Fintype n] [Nontrivial n]
    [Semiring R] [Semiring B] [IsReduced B] (φ : Matrix n n R →ₙ+* B) : φ = 0 := by
  classical
  have hne : ∀ (i j : n) (hij : i ≠ j) (r : R), φ (Matrix.single i j r) = 0 := by
    intro i j hij r
    have hsq : φ (Matrix.single i j r) ^ 2 = 0 := by
      rw [sq, ← map_mul, Matrix.single_mul_single_of_ne r i j i hij.symm r, map_zero]
    exact IsReduced.eq_zero _ ⟨2, hsq⟩
  have hsingle : ∀ (i j : n) (r : R), φ (Matrix.single i j r) = 0 := by
    intro i j r
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hki⟩ := exists_ne i
      have hfac : Matrix.single i i r = Matrix.single i k r * Matrix.single k i 1 := by
        rw [Matrix.single_mul_single_same, mul_one]
      rw [hfac, map_mul, hne i k hki.symm r, zero_mul]
    · exact hne i j hij r
  ext M
  rw [Matrix.matrix_eq_sum_single M]
  simp [hsingle]

end NonUnitalRingHom

end Matrix
