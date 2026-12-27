/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace Erdos1039

/-- The radius $\rho$ of the largest open disc contained in $\{w : \lvert\prod_i (w - z_i)\rvert < 1\}$.
-/
noncomputable def ρ {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}}

section Helpers

open Filter Topology

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma tendsto_sum_finset {ι α : Type*} [DecidableEq ι] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Elementary Blaschke product power-series coefficients -/

private noncomputable def blaschkeT (a : ℂ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => u 0
  | m + 1 => u (m + 1) + starRingEnd ℂ a * blaschkeT a u m

private noncomputable def blaschkeStep (a : ℂ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => -a * u 0
  | m + 1 => -a * u (m + 1) + ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * blaschkeT a u m

private lemma blaschkeStep_norm_sq_step (a u1 t : ℂ) :
    ‖-a * u1 + ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * t‖ ^ 2 +
      (1 - ‖a‖ ^ 2) * ‖u1 + starRingEnd ℂ a * t‖ ^ 2 =
    ‖u1‖ ^ 2 + (1 - ‖a‖ ^ 2) * ‖t‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma blaschkeStep_norm_sq_sum (a : ℂ) (u : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ‖blaschkeStep a u m‖ ^ 2 +
      (1 - ‖a‖ ^ 2) * ‖blaschkeT a u N‖ ^ 2 =
    ∑ m ∈ Finset.range (N + 1), ‖u m‖ ^ 2 := by
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, blaschkeStep, blaschkeT, norm_mul, norm_neg]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ (n := N + 1), Finset.sum_range_succ (n := N + 1)]
    have hstep := blaschkeStep_norm_sq_step a (u (N + 1)) (blaschkeT a u N)
    have h1 : blaschkeStep a u (N + 1) = -a * u (N + 1) + ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * blaschkeT a u N := rfl
    have h2 : blaschkeT a u (N + 1) = u (N + 1) + starRingEnd ℂ a * blaschkeT a u N := rfl
    rw [h1, h2]
    linarith

private lemma blaschkeStep_recurrence (a : ℂ) (u : ℕ → ℂ) (m : ℕ) :
    blaschkeStep a u (m + 1) - starRingEnd ℂ a * blaschkeStep a u m =
      u m - a * u (m + 1) := by
  cases m with
  | zero =>
    apply Complex.ext <;>
      simp [blaschkeStep, blaschkeT, Complex.sq_norm, Complex.normSq_apply] <;> ring
  | succ m =>
    apply Complex.ext <;>
      simp [blaschkeStep, blaschkeT, Complex.sq_norm, Complex.normSq_apply] <;> ring

private lemma blaschkeStep_partial_sum (a : ℂ) (u : ℕ → ℂ) (w : ℂ) (N : ℕ) :
    (1 - starRingEnd ℂ a * w) * ∑ m ∈ Finset.range (N + 1), blaschkeStep a u m * w ^ m =
      (w - a) * ∑ m ∈ Finset.range (N + 1), u m * w ^ m -
        w ^ (N + 1) * (u N + starRingEnd ℂ a * blaschkeStep a u N) := by
  induction N with
  | zero =>
    apply Complex.ext <;>
      simp [blaschkeStep, Complex.sq_norm, Complex.normSq_apply] <;> ring
  | succ N ih =>
    rw [Finset.sum_range_succ (n := N + 1), Finset.sum_range_succ (n := N + 1), mul_add, mul_add, ih]
    have hrec := blaschkeStep_recurrence a u N
    linear_combination w ^ (N + 1) * hrec

private noncomputable def blaschkeSeq : List ℂ → ℕ → ℂ
  | [] => fun m => if m = 0 then 1 else 0
  | a :: vs => blaschkeStep a (blaschkeSeq vs)

private lemma blaschkeSeq_zero (vs : List ℂ) :
    blaschkeSeq vs 0 = (vs.map (fun v => -v)).prod := by
  induction vs with
  | nil => simp [blaschkeSeq]
  | cons a vs ih => simp [blaschkeSeq, blaschkeStep, ih]

private lemma blaschkeSeq_norm_sq_sum_le (vs : List ℂ) (hvs : ∀ v ∈ vs, ‖v‖ < 1) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ‖blaschkeSeq vs m‖ ^ 2 ≤ 1 := by
  induction vs with
  | nil =>
    have : ∑ m ∈ Finset.range (N + 1), ‖blaschkeSeq [] m‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [blaschkeSeq]
      · intro m _ hm; simp [blaschkeSeq, hm]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    linarith
  | cons a vs ih =>
    have ha : ‖a‖ < 1 := hvs a (List.mem_cons_self ..)
    have hvs' : ∀ v ∈ vs, ‖v‖ < 1 := fun v hv => hvs v (List.mem_cons_of_mem a hv)
    have hd : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hsum := blaschkeStep_norm_sq_sum a (blaschkeSeq vs) N
    have hle := ih hvs'
    have hnn : 0 ≤ (1 - ‖a‖ ^ 2) * ‖blaschkeT a (blaschkeSeq vs) N‖ ^ 2 := by positivity
    change ∑ m ∈ Finset.range (N + 1), ‖blaschkeStep a (blaschkeSeq vs) m‖ ^ 2 ≤ 1
    linarith

private lemma blaschkeSeq_norm_le_one (vs : List ℂ) (hvs : ∀ v ∈ vs, ‖v‖ < 1) (m : ℕ) :
    ‖blaschkeSeq vs m‖ ≤ 1 := by
  have hsum := blaschkeSeq_norm_sq_sum_le vs hvs m
  have hsingle : ‖blaschkeSeq vs m‖ ^ 2 ≤ ∑ k ∈ Finset.range (m + 1), ‖blaschkeSeq vs k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖blaschkeSeq vs k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  nlinarith [norm_nonneg (blaschkeSeq vs m)]

private lemma blaschkeSeq_tendsto_eval (vs : List ℂ) (hvs : ∀ v ∈ vs, ‖v‖ < 1)
    (w : ℂ) (hw : ‖w‖ < 1) :
    Tendsto (fun N => ∑ m ∈ Finset.range (N + 1), blaschkeSeq vs m * w ^ m) atTop
      (𝓝 ((vs.map (fun v => (w - v) / (1 - starRingEnd ℂ v * w))).prod)) := by
  induction vs with
  | nil =>
    have hconst : (fun N => ∑ m ∈ Finset.range (N + 1), blaschkeSeq [] m * w ^ m) = fun _ => 1 := by
      funext N
      rw [Finset.sum_eq_single 0]
      · simp [blaschkeSeq]
      · intro m _ hm; simp [blaschkeSeq, hm]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hconst]
    simp
  | cons a vs ih =>
    have ha : ‖a‖ < 1 := hvs a (List.mem_cons_self ..)
    have hvs' : ∀ v ∈ vs, ‖v‖ < 1 := fun v hv => hvs v (List.mem_cons_of_mem a hv)
    have hdenom_ne : 1 - starRingEnd ℂ a * w ≠ 0 := by
      intro h0
      have h1 : starRingEnd ℂ a * w = 1 := (sub_eq_zero.mp h0).symm
      have hnorm : ‖starRingEnd ℂ a * w‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, Complex.norm_conj] at hnorm
      nlinarith [norm_nonneg a, norm_nonneg w]
    have hrem : Tendsto (fun N => w ^ (N + 1) *
        (blaschkeSeq vs N + starRingEnd ℂ a * blaschkeSeq (a :: vs) N)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound_lim : Tendsto (fun N : ℕ => ‖w‖ ^ (N + 1) * 2) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw).comp
          (tendsto_add_atTop_nat 1)).mul_const 2
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hbound_lim
      rw [norm_mul, norm_pow]
      have h1 : ‖blaschkeSeq vs N‖ ≤ 1 := blaschkeSeq_norm_le_one vs hvs' N
      have h2 : ‖blaschkeSeq (a :: vs) N‖ ≤ 1 := blaschkeSeq_norm_le_one (a :: vs) hvs N
      have h3 : ‖blaschkeSeq vs N + starRingEnd ℂ a * blaschkeSeq (a :: vs) N‖ ≤ 2 := by
        calc
          ‖blaschkeSeq vs N + starRingEnd ℂ a * blaschkeSeq (a :: vs) N‖
              ≤ ‖blaschkeSeq vs N‖ + ‖starRingEnd ℂ a * blaschkeSeq (a :: vs) N‖ := norm_add_le _ _
          _ = ‖blaschkeSeq vs N‖ + ‖a‖ * ‖blaschkeSeq (a :: vs) N‖ := by
              rw [norm_mul, Complex.norm_conj]
          _ ≤ 1 + 1 * 1 := by nlinarith [norm_nonneg a, norm_nonneg (blaschkeSeq (a :: vs) N)]
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hprod_lim : Tendsto (fun N =>
        (1 - starRingEnd ℂ a * w) * ∑ m ∈ Finset.range (N + 1), blaschkeSeq (a :: vs) m * w ^ m)
        atTop (𝓝 ((w - a) * (vs.map (fun v => (w - v) / (1 - starRingEnd ℂ v * w))).prod)) := by
      have heq : (fun N => (1 - starRingEnd ℂ a * w) *
          ∑ m ∈ Finset.range (N + 1), blaschkeSeq (a :: vs) m * w ^ m) =
          fun N => (w - a) * ∑ m ∈ Finset.range (N + 1), blaschkeSeq vs m * w ^ m -
            w ^ (N + 1) * (blaschkeSeq vs N + starRingEnd ℂ a * blaschkeSeq (a :: vs) N) := by
        funext N
        exact blaschkeStep_partial_sum a (blaschkeSeq vs) w N
      rw [heq]
      simpa using (tendsto_const_nhds.mul (ih hvs')).sub hrem
    have hdiv := hprod_lim.div_const (1 - starRingEnd ℂ a * w)
    have hsimp : (fun N => ((1 - starRingEnd ℂ a * w) *
        ∑ m ∈ Finset.range (N + 1), blaschkeSeq (a :: vs) m * w ^ m) /
        (1 - starRingEnd ℂ a * w)) =
        fun N => ∑ m ∈ Finset.range (N + 1), blaschkeSeq (a :: vs) m * w ^ m := by
      funext N; exact mul_div_cancel_left₀ _ hdenom_ne
    rw [hsimp] at hdiv
    simpa [List.map_cons, List.prod_cons, mul_div_assoc, div_mul_eq_mul_div] using hdiv

/-! ### Part 2: Kernel Cauchy–Schwarz inequality (2.2) -/

private lemma sum_kernel_ge {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ < 1) :
    (n : ℝ) ^ 2 / (1 - ∏ i, ‖v i‖ ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, ((1 - starRingEnd ℂ (v i) * v j)⁻¹).re := by
  let vs : List ℂ := List.ofFn v
  have hvs : ∀ x ∈ vs, ‖x‖ < 1 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hv i
  let b : ℕ → ℂ := blaschkeSeq vs
  let lam : ℂ := b 0
  have hlam_norm : ‖lam‖ ^ 2 = ∏ i : Fin n, ‖v i‖ ^ 2 := by
    have h0 : lam = (vs.map (fun x => -x)).prod := blaschkeSeq_zero vs
    have hnorm : ‖lam‖ = ∏ i : Fin n, ‖v i‖ := by
      rw [h0, List.map_ofFn, List.prod_ofFn]
      simp [norm_prod]
    rw [hnorm, ← Finset.prod_pow]
  have hlam_lt : ∏ i : Fin n, ‖v i‖ ^ 2 < 1 := by
    obtain ⟨i0⟩ := Fin.pos_iff_nonempty.mp hn
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have h0 : ‖v i0‖ ^ 2 < 1 := by nlinarith [hv i0, norm_nonneg (v i0)]
    have hrest : ∏ j ∈ Finset.univ.erase i0, ‖v j‖ ^ 2 ≤ 1 := by
      calc
        ∏ j ∈ Finset.univ.erase i0, ‖v j‖ ^ 2 ≤ ∏ _j ∈ Finset.univ.erase i0, (1 : ℝ) :=
          prod_le_prod_real _ (fun _ _ => sq_nonneg _) fun j _ => by
            nlinarith [hv j, norm_nonneg (v j)]
        _ = 1 := by simp
    have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i0, ‖v j‖ ^ 2 :=
      Finset.prod_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg ‖v i0‖]
  let h : ℕ → ℂ := fun m => (if m = 0 then (1 : ℂ) else 0) - starRingEnd ℂ lam * b m
  let S : ℕ → ℂ := fun m => ∑ i : Fin n, (v i) ^ m
  have hh_norm_le : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), ‖h m‖ ^ 2 ≤ 1 - ‖lam‖ ^ 2 := by
    intro N
    have hsum_b := blaschkeSeq_norm_sq_sum_le vs hvs N
    have hsplit : ∑ m ∈ Finset.range (N + 1), ‖h m‖ ^ 2 =
        ‖h 0‖ ^ 2 + ∑ m ∈ Finset.Ico 1 (N + 1), ‖h m‖ ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos N), Finset.sum_range_one]
    have hsplit_b : ∑ m ∈ Finset.range (N + 1), ‖b m‖ ^ 2 =
        ‖b 0‖ ^ 2 + ∑ m ∈ Finset.Ico 1 (N + 1), ‖b m‖ ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos N), Finset.sum_range_one]
    have hh0 : ‖h 0‖ ^ 2 = (1 - ‖lam‖ ^ 2) ^ 2 := by
      have h0eq : h 0 = ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) := by
        simp only [h, ↓reduceIte, lam]
        apply Complex.ext
        · simp [Complex.sq_norm, Complex.normSq_apply]
        · simp [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h0eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hhtail : ∑ m ∈ Finset.Ico 1 (N + 1), ‖h m‖ ^ 2 =
        ‖lam‖ ^ 2 * ∑ m ∈ Finset.Ico 1 (N + 1), ‖b m‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hm).1
      simp only [h, hm0, ↓reduceIte, zero_sub, norm_neg, norm_mul, Complex.norm_conj, mul_pow]
    rw [hsplit, hh0, hhtail]
    have htail_le : ∑ m ∈ Finset.Ico 1 (N + 1), ‖b m‖ ^ 2 ≤ 1 - ‖lam‖ ^ 2 := by
      change ∑ m ∈ Finset.Ico 1 (N + 1), ‖b m‖ ^ 2 ≤ 1 - ‖b 0‖ ^ 2
      linarith
    nlinarith [sq_nonneg ‖lam‖]
  have hS_lim : Tendsto (fun N => ∑ m ∈ Finset.range (N + 1), ‖S m‖ ^ 2) atTop
      (𝓝 (∑ i : Fin n, ∑ j : Fin n, ((1 - starRingEnd ℂ (v i) * v j)⁻¹).re)) := by
    have hterm : ∀ m : ℕ, ‖S m‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ((starRingEnd ℂ (v i) * v j) ^ m).re := by
      intro m
      have h1 : ((‖S m‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (S m) * S m := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : starRingEnd ℂ (S m) * S m =
          ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ (v i) * v j) ^ m := by
        simp only [S, map_sum, map_pow, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [mul_pow]
      have h3 := congrArg Complex.re (h1.trans h2)
      rw [Complex.ofReal_re, Complex.re_sum] at h3
      simp_rw [Complex.re_sum] at h3
      exact h3
    have hswap : (fun N => ∑ m ∈ Finset.range (N + 1), ‖S m‖ ^ 2) =
        fun N => ∑ i : Fin n, ∑ j : Fin n,
          (∑ m ∈ Finset.range (N + 1), (starRingEnd ℂ (v i) * v j) ^ m).re := by
      funext N
      simp_rw [hterm, Complex.re_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    rw [hswap]
    refine tendsto_sum_finset _ fun i _ => tendsto_sum_finset _ fun j _ => ?_
    have hnorm : ‖starRingEnd ℂ (v i) * v j‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [hv i, hv j, norm_nonneg (v i), norm_nonneg (v j)]
    have hgeom : Tendsto (fun N => ∑ m ∈ Finset.range (N + 1), (starRingEnd ℂ (v i) * v j) ^ m)
        atTop (𝓝 ((1 - starRingEnd ℂ (v i) * v j)⁻¹)) :=
      (hasSum_geometric_of_norm_lt_one hnorm).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact (Complex.continuous_re.tendsto _).comp hgeom
  have hinner_lim : Tendsto (fun N => (∑ m ∈ Finset.range (N + 1), S m * h m).re) atTop
      (𝓝 (n : ℝ)) := by
    have hrewrite : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), S m * h m =
        (n : ℂ) - starRingEnd ℂ lam *
          ∑ i : Fin n, ∑ m ∈ Finset.range (N + 1), b m * (v i) ^ m := by
      intro N
      have h1 : ∑ m ∈ Finset.range (N + 1), S m * (if m = 0 then (1 : ℂ) else 0) = (n : ℂ) := by
        rw [Finset.sum_eq_single 0]
        · simp [S]
        · intro m _ hm; simp [hm]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
      calc
        ∑ m ∈ Finset.range (N + 1), S m * h m
            = ∑ m ∈ Finset.range (N + 1),
                (S m * (if m = 0 then (1 : ℂ) else 0) - S m * (starRingEnd ℂ lam * b m)) := by
              apply Finset.sum_congr rfl; intro m _; simp only [h, mul_sub]
        _ = (n : ℂ) - ∑ m ∈ Finset.range (N + 1), S m * (starRingEnd ℂ lam * b m) := by
              rw [Finset.sum_sub_distrib, h1]
        _ = (n : ℂ) - starRingEnd ℂ lam *
              ∑ i : Fin n, ∑ m ∈ Finset.range (N + 1), b m * (v i) ^ m := by
              congr 1
              rw [Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro m _
              simp only [S, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _; ring
    have hzero : ∀ i : Fin n,
        Tendsto (fun N => ∑ m ∈ Finset.range (N + 1), b m * (v i) ^ m) atTop (𝓝 0) := by
      intro i
      have heval := blaschkeSeq_tendsto_eval vs hvs (v i) (hv i)
      have hmem : v i ∈ vs := List.mem_ofFn.mpr ⟨i, rfl⟩
      have hprod0 : (vs.map (fun x => (v i - x) / (1 - starRingEnd ℂ x * v i))).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨v i, hmem, by simp⟩)
      simpa [b, hprod0] using heval
    have hcl : Tendsto (fun N => ∑ m ∈ Finset.range (N + 1), S m * h m) atTop (𝓝 (n : ℂ)) := by
      simp_rw [hrewrite]
      have hsum0 : Tendsto (fun N => ∑ i : Fin n, ∑ m ∈ Finset.range (N + 1), b m * (v i) ^ m)
          atTop (𝓝 0) := by
        simpa using tendsto_sum_finset (Finset.univ : Finset (Fin n)) fun i _ => hzero i
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum0)
    have hre := (Complex.continuous_re.tendsto (n : ℂ)).comp hcl
    simpa only [Function.comp_def, Complex.natCast_re] using hre
  have hcs : ∀ N : ℕ, ((∑ m ∈ Finset.range (N + 1), S m * h m).re) ^ 2 ≤
      (∑ m ∈ Finset.range (N + 1), ‖S m‖ ^ 2) * (1 - ‖lam‖ ^ 2) := by
    intro N
    have hle1 : |(∑ m ∈ Finset.range (N + 1), S m * h m).re| ≤
        ∑ m ∈ Finset.range (N + 1), ‖S m‖ * ‖h m‖ := by
      calc
        |(∑ m ∈ Finset.range (N + 1), S m * h m).re|
            ≤ ‖∑ m ∈ Finset.range (N + 1), S m * h m‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ m ∈ Finset.range (N + 1), ‖S m * h m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Finset.range (N + 1), ‖S m‖ * ‖h m‖ := by
            apply Finset.sum_congr rfl; intro m _; exact norm_mul _ _
    have hsq1 : ((∑ m ∈ Finset.range (N + 1), S m * h m).re) ^ 2 ≤
        (∑ m ∈ Finset.range (N + 1), ‖S m‖ * ‖h m‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (∑ m ∈ Finset.range (N + 1), S m * h m).re]) hle1
    have hcs_fin : (∑ m ∈ Finset.range (N + 1), ‖S m‖ * ‖h m‖) ^ 2 ≤
        (∑ m ∈ Finset.range (N + 1), ‖S m‖ ^ 2) * (∑ m ∈ Finset.range (N + 1), ‖h m‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hS_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1), ‖S m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hsq1.trans (hcs_fin.trans (mul_le_mul_of_nonneg_left (hh_norm_le N) hS_nn))
  have hlim_ineq : (n : ℝ) ^ 2 ≤
      (∑ i : Fin n, ∑ j : Fin n, ((1 - starRingEnd ℂ (v i) * v j)⁻¹).re) * (1 - ‖lam‖ ^ 2) :=
    le_of_tendsto_of_tendsto (hinner_lim.pow 2) (hS_lim.mul_const _) (Eventually.of_forall hcs)
  rw [hlam_norm] at hlim_ineq
  exact (div_le_iff₀ (sub_pos.mpr hlam_lt)).mpr hlim_ineq

/-! ### Part 3: Lemma 2.1 (Kernel product on the unit circle) -/

private lemma hasDerivAt_log_norm_one_sub (z : ℂ) (hz : ‖z‖ = 1) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun t : ℝ => Real.log ‖1 - (t : ℂ) * z‖)
      ((1 - ((1 - (a : ℂ) * z)⁻¹).re) / a) a := by
  have hnorm_sq : ∀ t : ℝ, ‖1 - (t : ℂ) * z‖ ^ 2 = 1 - 2 * t * z.re + t ^ 2 := by
    intro t
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hz
      simp only [Complex.sq_norm, Complex.normSq_apply] at h
      nlinarith
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  have hpos : ∀ t : ℝ, t ∈ Set.Ioo (-1 : ℝ) 1 → 0 < 1 - 2 * t * z.re + t ^ 2 := by
    intro t ht
    rw [← hnorm_sq t]
    have hne : 1 - (t : ℂ) * z ≠ 0 := by
      intro h0
      have h1 : (t : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖(t : ℂ) * z‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one] at hn
      have : |t| < 1 := abs_lt.mpr ht
      linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hfn_eq : (fun t : ℝ => Real.log ‖1 - (t : ℂ) * z‖) =ᶠ[𝓝 a]
      fun t : ℝ => (1 / 2 : ℝ) * Real.log (1 - 2 * t * z.re + t ^ 2) := by
    filter_upwards [Ioo_mem_nhds (by linarith : (-1 : ℝ) < a) ha1] with t ht
    have hnn : 0 < ‖1 - (t : ℂ) * z‖ := by
      have hp := hpos t ht
      rw [← hnorm_sq t] at hp
      exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at hp; norm_num at hp)
    rw [← hnorm_sq t, Real.log_pow]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfn_eq
  have hpoly : HasDerivAt (fun t : ℝ => 1 - 2 * t * z.re + t ^ 2) (-2 * z.re + 2 * a) a := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t * z.re) (0 - 2 * 1 * z.re) a :=
      (hasDerivAt_const a (1 : ℝ)).sub (((hasDerivAt_id a).const_mul 2).mul_const z.re)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a ^ 1) a := by
      simpa using (hasDerivAt_pow 2 a)
    convert h1.add h2 using 1; ring
  have hlog := (hpoly.log (hpos a ⟨by linarith, ha1⟩).ne').const_mul (1 / 2 : ℝ)
  have hre : ((1 - (a : ℂ) * z)⁻¹).re = (1 - a * z.re) / (1 - 2 * a * z.re + a ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hnorm_sq a]
    simp [Complex.sub_re, Complex.mul_re]
  convert hlog using 1
  rw [hre]
  set d : ℝ := 1 - 2 * a * z.re + a ^ 2
  have hd_ne : d ≠ 0 := (hpos a ⟨by linarith, ha1⟩).ne'
  field_simp [ha0.ne', hd_ne]
  dsimp only [d]
  ring

private lemma kernel_prod_le_unit_circle {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∏ i : Fin n, ∏ j : Fin n, ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖ ≤ (1 - a ^ n) ^ n := by
  by_cases ha_eq : a = 0
  · subst ha_eq
    have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0]
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
  let F : ℝ → ℝ := fun t =>
    (∑ i : Fin n, ∑ j : Fin n, Real.log ‖1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j)‖) -
      (n : ℝ) * Real.log (1 - t ^ n)
  have hnorm1 : ∀ i j : Fin n, ‖starRingEnd ℂ (u i) * u j‖ = 1 := fun i j => by
    rw [norm_mul, Complex.norm_conj, hu i, hu j, mul_one]
  have hF_cont : ContinuousOn F (Set.Icc 0 a) := by
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_sum_finset _ fun i _ => continuousOn_sum_finset _ fun j _ => ?_
      refine ContinuousOn.log ?_ ?_
      · exact (continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const))).norm.continuousOn
      · intro t ht
        have hne : 1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j) ≠ 0 := by
          intro h0
          have h1 : (t : ℂ) * (starRingEnd ℂ (u i) * u j) = 1 := (sub_eq_zero.mp h0).symm
          have hnrm : ‖(t : ℂ) * (starRingEnd ℂ (u i) * u j)‖ = 1 := by rw [h1, norm_one]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm1 i j, mul_one] at hnrm
          rw [abs_of_nonneg ht.1] at hnrm
          linarith [ht.2]
        exact norm_ne_zero_iff.mpr hne
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact (continuous_const.sub (continuous_pow n)).continuousOn
      · intro t ht
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 ha1
        have hpow : t ^ n < 1 := pow_lt_one₀ ht.1 ht1 (by omega)
        linarith
  have hF_deriv : ∀ t ∈ Set.Ioo 0 a, HasDerivAt F
      (((∑ i : Fin n, ∑ j : Fin n, (1 - ((1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j))⁻¹).re)) / t) -
        (n : ℝ) * (-(n : ℝ) * t ^ (n - 1) / (1 - t ^ n))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_trans ht.2 ha1
    have hsum : HasDerivAt (fun s : ℝ =>
        ∑ i : Fin n, ∑ j : Fin n, Real.log ‖1 - (s : ℂ) * (starRingEnd ℂ (u i) * u j)‖)
        ((∑ i : Fin n, ∑ j : Fin n, (1 - ((1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j))⁻¹).re)) / t) t := by
      have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ =>
        HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun j _ =>
          hasDerivAt_log_norm_one_sub (starRingEnd ℂ (u i) * u j) (hnorm1 i j) t ht0 ht1
      convert hd using 1
      simp_rw [Finset.sum_div]
    have hlog2 : HasDerivAt (fun s : ℝ => (n : ℝ) * Real.log (1 - s ^ n))
        ((n : ℝ) * (-(n : ℝ) * t ^ (n - 1) / (1 - t ^ n))) t := by
      have hp : HasDerivAt (fun s : ℝ => 1 - s ^ n) (-(n : ℝ) * t ^ (n - 1)) t := by
        simpa [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow n t)
      have hpos : 1 - t ^ n ≠ 0 := by
        have : t ^ n < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
        linarith
      exact (hp.log hpos).const_mul (n : ℝ)
    exact hsum.sub hlog2
  have hF_nonpos : ∀ t ∈ Set.Ioo 0 a, deriv F t ≤ 0 := by
    intro t ht
    rw [(hF_deriv t ht).deriv]
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_trans ht.2 ha1
    let v : Fin n → ℂ := fun i => ((Real.sqrt t : ℝ) : ℂ) * u i
    have hv_norm : ∀ i : Fin n, ‖v i‖ = Real.sqrt t := fun i => by
      simp [v, Real.norm_of_nonneg (Real.sqrt_nonneg t), hu i]
    have hv_lt : ∀ i : Fin n, ‖v i‖ < 1 := fun i => by
      rw [hv_norm i]
      exact (Real.sqrt_lt' one_pos).mpr (by linarith)
    have hcs := sum_kernel_ge hn v hv_lt
    have hprod_v : ∏ i : Fin n, ‖v i‖ ^ 2 = t ^ n := by
      have : ∀ i : Fin n, ‖v i‖ ^ 2 = t := fun i => by
        rw [hv_norm i, Real.sq_sqrt ht0.le]
      simp [this]
    have hv_mul : ∀ i j : Fin n, starRingEnd ℂ (v i) * v j =
        (t : ℂ) * (starRingEnd ℂ (u i) * u j) := fun i j => by
      simp only [v, map_mul, Complex.conj_ofReal]
      have hsq : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0.le]
      calc
        ((Real.sqrt t : ℝ) : ℂ) * starRingEnd ℂ (u i) * (((Real.sqrt t : ℝ) : ℂ) * u j)
            = (((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ)) *
                (starRingEnd ℂ (u i) * u j) := by ring
        _ = (t : ℂ) * (starRingEnd ℂ (u i) * u j) := by rw [hsq]
    rw [hprod_v] at hcs
    simp_rw [hv_mul] at hcs
    have hsum_one : ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) = (n : ℝ) ^ 2 := by
      simp [sq]
    have hsum_split : ∑ i : Fin n, ∑ j : Fin n,
        (1 - ((1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j))⁻¹).re) =
        (n : ℝ) ^ 2 - ∑ i : Fin n, ∑ j : Fin n,
          ((1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j))⁻¹).re := by
      simp_rw [Finset.sum_sub_distrib, hsum_one]
    rw [hsum_split]
    have h1mtn : 0 < 1 - t ^ n := sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega))
    have hpow_mul : t * t ^ (n - 1) = t ^ n := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ']
    have hnum_le : (n : ℝ) ^ 2 - ∑ i : Fin n, ∑ j : Fin n,
        ((1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j))⁻¹).re ≤
        -(n : ℝ) ^ 2 * t ^ n / (1 - t ^ n) := by
      have h1 : (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (1 - t ^ n) = -(n : ℝ) ^ 2 * t ^ n / (1 - t ^ n) := by
        field_simp [h1mtn.ne']; ring
      linarith
    have hdiv_le : ((n : ℝ) ^ 2 - ∑ i : Fin n, ∑ j : Fin n,
        ((1 - (t : ℂ) * (starRingEnd ℂ (u i) * u j))⁻¹).re) / t ≤
        (-(n : ℝ) ^ 2 * t ^ n / (1 - t ^ n)) / t :=
      div_le_div_of_nonneg_right hnum_le ht0.le
    have hrhs_eq : (-(n : ℝ) ^ 2 * t ^ n / (1 - t ^ n)) / t =
        (n : ℝ) * (-(n : ℝ) * t ^ (n - 1) / (1 - t ^ n)) := by
      rw [← hpow_mul]
      field_simp [ht0.ne', h1mtn.ne']
    linarith
  have hanti : AntitoneOn F (Set.Icc 0 a) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hF_cont
      (fun t ht => (hF_deriv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => hF_nonpos t (by simpa [interior_Icc] using ht))
  have hFa_le_F0 : F a ≤ F 0 := hanti ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  have hF0 : F 0 = 0 := by
    have hn0 : n ≠ 0 := by omega
    simp [F, zero_pow hn0]
  rw [hF0] at hFa_le_F0
  have hlog_le : ∑ i : Fin n, ∑ j : Fin n, Real.log ‖1 - (a : ℂ) * (starRingEnd ℂ (u i) * u j)‖ ≤
      (n : ℝ) * Real.log (1 - a ^ n) := by
    linarith
  have hprod_pos : ∀ i j : Fin n, 0 < ‖1 - (a : ℂ) * (starRingEnd ℂ (u i) * u j)‖ := by
    intro i j
    refine norm_pos_iff.mpr fun h0 => ?_
    have h1 : (a : ℂ) * (starRingEnd ℂ (u i) * u j) = 1 := (sub_eq_zero.mp h0).symm
    have hnrm : ‖(a : ℂ) * (starRingEnd ℂ (u i) * u j)‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm1 i j, mul_one, abs_of_nonneg ha0] at hnrm
    linarith
  have h1man : 0 < 1 - a ^ n := sub_pos.mpr (pow_lt_one₀ ha0 ha1 (by omega))
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sum] at hexp
  have hlhs : ∏ i : Fin n, Real.exp (∑ j : Fin n, Real.log ‖1 - (a : ℂ) * (starRingEnd ℂ (u i) * u j)‖) =
      ∏ i : Fin n, ∏ j : Fin n, ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖ := by
    apply Finset.prod_congr rfl; intro i _
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl; intro j _
    rw [Real.exp_log (hprod_pos i j), mul_assoc]
  have hrhs : Real.exp ((n : ℝ) * Real.log (1 - a ^ n)) = (1 - a ^ n) ^ n := by
    rw [← Real.log_pow, Real.exp_log (pow_pos h1man n)]
  rw [hlhs, hrhs] at hexp
  exact hexp

/-! ### Part 4: Maximum modulus push to the unit circle & Lemma 2.2 -/

private lemma exists_unit_norm_ge_poly (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z₀ : ℂ) (hz₀ : ‖z₀‖ ≤ 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖f z₀‖ ≤ ‖f w‖ := by
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty :=
    ⟨1, by simp⟩
  obtain ⟨w, hw_mem, hw_max⟩ := hcomp.exists_isMaxOn hne hf.continuous.norm.continuousOn
  refine ⟨w, by simpa [Metric.mem_sphere] using hw_mem, ?_⟩
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.closedBall (0 : ℂ) 1)
    Metric.isBounded_closedBall hf.diffContOnCl (C := ‖f w‖) ?_
    (by simpa [Metric.mem_closedBall] using hz₀)
  · exact hle
  · intro z hz
    rw [frontier_closedBall (0 : ℂ) one_ne_zero] at hz
    exact hw_max hz

private lemma off_diag_kernel_prod_le {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖ ≤
      ((1 - a ^ n) / (1 - a)) ^ n := by
  suffices h : ∀ m : ℕ, ∀ v : Fin n → ℂ, (∀ i, ‖v i‖ ≤ 1) →
      (Finset.univ.filter fun i : Fin n => ‖v i‖ < 1).card ≤ m →
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖ ≤
        ((1 - a ^ n) / (1 - a)) ^ n from
    h n u hu (by calc
      (Finset.univ.filter fun i : Fin n => ‖u i‖ < 1).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n)
  intro m
  induction m with
  | zero =>
    intro v hv hcard
    have hv1 : ∀ i : Fin n, ‖v i‖ = 1 := by
      intro i
      by_contra hne
      have hlt : ‖v i‖ < 1 := lt_of_le_of_ne (hv i) hne
      have hmem : i ∈ Finset.univ.filter fun j : Fin n => ‖v j‖ < 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin n => ‖v j‖ < 1).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hfull := kernel_prod_le_unit_circle hn v hv1 ha0 ha1
    have hsplit : ∏ i : Fin n, ∏ j : Fin n, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖ =
        (1 - a) ^ n *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖ := by
      have hdiag : ∀ i : Fin n, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v i‖ = 1 - a := by
        intro i
        have hvv : starRingEnd ℂ (v i) * v i = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv1 i]; norm_num
        rw [mul_assoc, hvv, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc
        ∏ i : Fin n, ∏ j : Fin n, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖
            = ∏ i : Fin n, ((1 - a) *
                ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖) := by
              apply Finset.prod_congr rfl; intro i _
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hdiag i]
        _ = (1 - a) ^ n *
              ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsplit] at hfull
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos (sub_pos.mpr ha1) n)).mpr (by linarith)
  | succ m ih =>
    intro v hv hcard
    by_cases hempty : (Finset.univ.filter fun i : Fin n => ‖v i‖ < 1).card = 0
    · exact ih v hv (by omega)
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hk_lt : ‖v k‖ < 1 := (Finset.mem_filter.mp hk).2
    let q : ℂ → ℂ := fun z => ∏ j ∈ Finset.univ.erase k, (1 - (a : ℂ) * starRingEnd ℂ (v j) * z)
    have hq_diff : Differentiable ℂ q := by
      refine differentiable_prod_finset _ fun j _ => ?_
      exact (differentiable_const 1).sub ((differentiable_const _).mul differentiable_id)
    obtain ⟨w, hw1, hq_le⟩ := exists_unit_norm_ge_poly q hq_diff (v k) (hv k)
    let v' : Fin n → ℂ := Function.update v k w
    have hv' : ∀ i : Fin n, ‖v' i‖ ≤ 1 := by
      intro i
      by_cases hik : i = k
      · subst hik; simp [v', hw1]
      · simp [v', hik, hv i]
    have hcard' : (Finset.univ.filter fun i : Fin n => ‖v' i‖ < 1).card ≤ m := by
      have hsub : (Finset.univ.filter fun i : Fin n => ‖v' i‖ < 1) ⊆
          (Finset.univ.filter fun i : Fin n => ‖v i‖ < 1).erase k := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have hik : i ≠ k := by
          intro h; subst h; simp [v', hw1] at hi
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨hik, Finset.mem_univ i, by simpa [v', hik] using hi.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hk] at h1
      omega
    have hsymm : ∀ x y : ℂ, ‖1 - (a : ℂ) * starRingEnd ℂ x * y‖ =
        ‖1 - (a : ℂ) * starRingEnd ℂ y * x‖ := by
      intro x y
      rw [← Complex.norm_conj]
      congr 1
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    have hfactor : ∀ (g : Fin n → ℂ),
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (g i) * g j‖ =
        (∏ j ∈ Finset.univ.erase k, ‖1 - (a : ℂ) * starRingEnd ℂ (g j) * g k‖) ^ 2 *
        ∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.univ.erase k).erase i,
          ‖1 - (a : ℂ) * starRingEnd ℂ (g i) * g j‖ := by
      intro g
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hrow_k : ∏ j ∈ Finset.univ.erase k, ‖1 - (a : ℂ) * starRingEnd ℂ (g k) * g j‖ =
          ∏ j ∈ Finset.univ.erase k, ‖1 - (a : ℂ) * starRingEnd ℂ (g j) * g k‖ :=
        Finset.prod_congr rfl fun j _ => hsymm (g k) (g j)
      have hother : ∏ i ∈ Finset.univ.erase k, ∏ j ∈ Finset.univ.erase i,
            ‖1 - (a : ℂ) * starRingEnd ℂ (g i) * g j‖ =
          (∏ i ∈ Finset.univ.erase k, ‖1 - (a : ℂ) * starRingEnd ℂ (g i) * g k‖) *
          ∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.univ.erase k).erase i,
            ‖1 - (a : ℂ) * starRingEnd ℂ (g i) * g j‖ := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        have hki : k ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ k⟩
        rw [← Finset.mul_prod_erase _ _ hki]
        congr 1
        apply Finset.prod_congr _ fun _ _ => rfl
        rw [Finset.erase_right_comm]
      rw [hrow_k, hother, sq, mul_assoc]
    have hprod_le :
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖ ≤
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (v' i) * v' j‖ := by
      rw [hfactor v, hfactor v']
      have hrest :
          ∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.univ.erase k).erase i,
            ‖1 - (a : ℂ) * starRingEnd ℂ (v i) * v j‖ =
          ∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.univ.erase k).erase i,
            ‖1 - (a : ℂ) * starRingEnd ℂ (v' i) * v' j‖ := by
        apply Finset.prod_congr rfl; intro i hi
        apply Finset.prod_congr rfl; intro j hj
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [v', hik, hjk]
      rw [hrest]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      have hq_v : ‖q (v k)‖ = ∏ j ∈ Finset.univ.erase k, ‖1 - (a : ℂ) * starRingEnd ℂ (v j) * v k‖ := by
        simp [q, norm_prod]
      have hq_w : ‖q w‖ = ∏ j ∈ Finset.univ.erase k, ‖1 - (a : ℂ) * starRingEnd ℂ (v' j) * v' k‖ := by
        simp only [q, norm_prod]
        apply Finset.prod_congr rfl; intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        simp [v', hjk]
      rw [← hq_v, ← hq_w]
      exact pow_le_pow_left₀ (norm_nonneg _) hq_le 2
    exact hprod_le.trans (ih v' hv' hcard')

/-! ### Part 5: Algebraic separation bound & Matched-product inequality (Prop 2.3) -/

private lemma sep_factor_le (u1 u2 : ℂ) (h1 : ‖u1‖ ≤ 1) (h2 : ‖u2‖ ≤ 1)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    ‖u1 - u2‖ ^ 2 + (lam - lam⁻¹) ^ 2 ≤
      lam ^ 2 * ‖1 - ((lam ^ 2)⁻¹ : ℝ) * starRingEnd ℂ u1 * u2‖ ^ 2 := by
  have hlam_pos : 0 < lam := by linarith
  have ha : 0 ≤ (lam ^ 2)⁻¹ := by positivity
  have ha1 : (lam ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hD1 : 0 ≤ 1 - ‖u1‖ ^ 2 := by nlinarith [norm_nonneg u1]
  have hD2 : 0 ≤ 1 - ‖u2‖ ^ 2 := by nlinarith [norm_nonneg u2]
  have hid : lam ^ 2 * ‖1 - ((lam ^ 2)⁻¹ : ℝ) * starRingEnd ℂ u1 * u2‖ ^ 2 -
      (‖u1 - u2‖ ^ 2 + (lam - lam⁻¹) ^ 2) =
      (1 - (lam ^ 2)⁻¹) * ((1 - ‖u1‖ ^ 2) + (1 - ‖u2‖ ^ 2)) +
      (lam ^ 2)⁻¹ * (1 - ‖u1‖ ^ 2) * (1 - ‖u2‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    field_simp [hlam_pos.ne']
    ring
  have h1m : 0 ≤ (1 - (lam ^ 2)⁻¹) * ((1 - ‖u1‖ ^ 2) + (1 - ‖u2‖ ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr ha1) (add_nonneg hD1 hD2)
  have h2m : 0 ≤ (lam ^ 2)⁻¹ * (1 - ‖u1‖ ^ 2) * (1 - ‖u2‖ ^ 2) :=
    mul_nonneg (mul_nonneg ha hD1) hD2
  linarith

private lemma separation_prod_le {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℂ)
    {A0 lam : ℝ} (hA0 : 0 < A0) (hy : ∀ i, ‖y i‖ ≤ A0) (hlam : 1 < lam) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖y i - y j‖ ^ 2 + (A0 * (lam - lam⁻¹)) ^ 2) ≤
      (A0 ^ 2 * lam ^ 2) ^ (n * (n - 1)) *
        ((1 - ((lam ^ 2)⁻¹) ^ n) / (1 - (lam ^ 2)⁻¹)) ^ (2 * n) := by
  let u : Fin n → ℂ := fun i => ((A0⁻¹ : ℝ) : ℂ) * y i
  have hu : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA0.le)]
    exact (inv_mul_le_iff₀ hA0).mpr (by simpa using hy i)
  let a : ℝ := (lam ^ 2)⁻¹
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hterm : ∀ i j : Fin n,
      ‖y i - y j‖ ^ 2 + (A0 * (lam - lam⁻¹)) ^ 2 ≤
        (A0 ^ 2 * lam ^ 2) * ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖ ^ 2 := by
    intro i j
    have hyu : y i - y j = (A0 : ℂ) * (u i - u j) := by
      simp only [u, ← mul_sub, ← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hA0.ne', Complex.ofReal_one, one_mul]
    rw [hyu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le, mul_pow, mul_pow, ← mul_add,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (sep_factor_le (u i) (u j) (hu i) (hu j) hlam.le) (sq_nonneg A0)
  have hprod1 :
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖y i - y j‖ ^ 2 + (A0 * (lam - lam⁻¹)) ^ 2) ≤
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        ((A0 ^ 2 * lam ^ 2) * ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖ ^ 2) := by
    refine prod_le_prod_real _ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun i _ => ?_
    exact prod_le_prod_real _ (fun _ _ => by positivity) fun j _ => hterm i j
  have hconst_prod :
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        ((A0 ^ 2 * lam ^ 2) * ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖ ^ 2) =
      (A0 ^ 2 * lam ^ 2) ^ (n * (n - 1)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖) ^ 2 := by
    have hcard_e : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i => by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_e, ← Finset.prod_pow]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm (n - 1) n]
  rw [hconst_prod] at hprod1
  have hoff := off_diag_kernel_prod_le hn u hu ha0 ha1
  have hpow2 : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      ‖1 - (a : ℂ) * starRingEnd ℂ (u i) * u j‖) ^ 2 ≤
      ((1 - a ^ n) / (1 - a)) ^ (2 * n) := by
    have hsq := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      hoff 2
    rw [← pow_mul, mul_comm n 2] at hsq
    exact hsq
  exact hprod1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))

private lemma matched_product_ineq {n : ℕ} (hn : 1 ≤ n) (z w : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (hw : ∀ i, ‖w i - z i‖ ≤ t) :
    ∏ i : Fin n, ‖∏ j : Fin n, (w i - z j)‖ ≤ ((1 + t) ^ n - 1) ^ n := by
  let A : ℝ := 1 + t
  have hA : 1 < A := by linarith
  have hA_pos : 0 < A := by linarith
  have hw_bdd : ∀ i : Fin n, ‖w i‖ ≤ A := fun i => by
    have h := norm_sub_le_norm_sub_add_norm_sub (w i) (z i) 0
    simp only [sub_zero] at h
    linarith [hw i, hz i]
  let P : ℝ := ∏ i : Fin n, ‖∏ j : Fin n, (w i - z j)‖
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hP_sq : P ^ 2 = (∏ i : Fin n, ‖w i - z i‖) ^ 2 *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖w i - z j‖ * ‖w j - z i‖) := by
    have h1 : P = (∏ i : Fin n, ‖w i - z i‖) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖w i - z j‖ := by
      simp only [P, norm_prod]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hswap : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖w i - z j‖ =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖w j - z i‖ := by
      have hcomm : ∀ (f : Fin n → Fin n → ℝ),
          ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j =
          ∏ i : Fin n, ∏ j : Fin n, (if i = j then 1 else f i j) := by
        intro f
        apply Finset.prod_congr rfl; intro i _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, one_mul]
        apply Finset.prod_congr rfl; intro j hj
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hji]
      rw [hcomm, hcomm, Finset.prod_comm]
      apply Finset.prod_congr rfl; intro i _
      apply Finset.prod_congr rfl; intro j _
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    rw [h1, mul_pow]
    congr 1
    rw [sq]
    conv_lhs => arg 2; rw [hswap]
    simp_rw [← Finset.prod_mul_distrib]
  have hpair : ∀ i j : Fin n,
      (‖w i - z j‖ * ‖w j - z i‖) ^ 2 ≤
        (‖z i - z j‖ ^ 2 + t ^ 2 / A) * (‖w i - w j‖ ^ 2 + t ^ 2 * A) := by
    intro i j
    have hid : (w i - z j) * (w j - z i) =
        (w i - z i) * (w j - z j) - (z i - z j) * (w i - w j) := by ring
    have htri : ‖w i - z j‖ * ‖w j - z i‖ ≤ ‖z i - z j‖ * ‖w i - w j‖ + t ^ 2 := by
      calc
        ‖w i - z j‖ * ‖w j - z i‖ = ‖(w i - z j) * (w j - z i)‖ := (norm_mul _ _).symm
        _ = ‖(w i - z i) * (w j - z j) - (z i - z j) * (w i - w j)‖ := by rw [hid]
        _ ≤ ‖(w i - z i) * (w j - z j)‖ + ‖(z i - z j) * (w i - w j)‖ := norm_sub_le _ _
        _ = ‖w i - z i‖ * ‖w j - z j‖ + ‖z i - z j‖ * ‖w i - w j‖ := by rw [norm_mul, norm_mul]
        _ ≤ t * t + ‖z i - z j‖ * ‖w i - w j‖ := by
            gcongr
            · exact hw i
            · exact hw j
        _ = ‖z i - z j‖ * ‖w i - w j‖ + t ^ 2 := by ring
    have hcs : (‖z i - z j‖ * ‖w i - w j‖ + t ^ 2) ^ 2 ≤
        (‖z i - z j‖ ^ 2 + t ^ 2 / A) * (‖w i - w j‖ ^ 2 + t ^ 2 * A) := by
      have hdiff : A * ((‖z i - z j‖ ^ 2 + t ^ 2 / A) * (‖w i - w j‖ ^ 2 + t ^ 2 * A) -
          (‖z i - z j‖ * ‖w i - w j‖ + t ^ 2) ^ 2) =
          t ^ 2 * (‖z i - z j‖ * A - ‖w i - w j‖) ^ 2 := by
        field_simp [hA_pos.ne']; ring
      have hnn : 0 ≤ t ^ 2 * (‖z i - z j‖ * A - ‖w i - w j‖) ^ 2 := by positivity
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) htri 2).trans hcs
  have hP4 : P ^ 4 ≤ t ^ (4 * n) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖z i - z j‖ ^ 2 + t ^ 2 / A)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖w i - w j‖ ^ 2 + t ^ 2 * A)) := by
    have hdiag : (∏ i : Fin n, ‖w i - z i‖) ^ 4 ≤ t ^ (4 * n) := by
      have h1 : ∏ i : Fin n, ‖w i - z i‖ ≤ t ^ n := by
        calc
          ∏ i : Fin n, ‖w i - z i‖ ≤ ∏ _i : Fin n, t :=
            prod_le_prod_real _ (fun _ _ => norm_nonneg _) fun i _ => hw i
          _ = t ^ n := by simp
      have h2 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) h1 4
      rw [← pow_mul, mul_comm n 4] at h2
      exact h2
    have hoff : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖w i - z j‖ * ‖w j - z i‖)) ^ 2 ≤
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖z i - z j‖ ^ 2 + t ^ 2 / A)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖w i - w j‖ ^ 2 + t ^ 2 * A)) := by
      simp_rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine prod_le_prod_real _ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun i _ => ?_
      exact prod_le_prod_real _ (fun _ _ => by positivity) fun j _ => hpair i j
    have hsq2 : P ^ 4 = ((∏ i : Fin n, ‖w i - z i‖) ^ 4) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖w i - z j‖ * ‖w j - z i‖)) ^ 2 := by
      have := congrArg (· ^ 2) hP_sq
      simpa [mul_pow, ← pow_mul] using this
    rw [hsq2, mul_assoc]
    exact mul_le_mul hdiag hoff (by positivity) (by positivity)
  let B : ℝ := Real.sqrt A
  have hB_gt : 1 < B := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hB_pos : 0 < B := by linarith
  have hB_sq : B ^ 2 = A := Real.sq_sqrt hA_pos.le
  have ht_eq1 : (1 * (B - B⁻¹)) ^ 2 = t ^ 2 / A := by
    have h1 : B - B⁻¹ = t / B := by
      field_simp [hB_pos.ne']
      linarith [hB_sq]
    rw [one_mul, h1, div_pow, hB_sq]
  have ht_eq2 : (A * (B - B⁻¹)) ^ 2 = t ^ 2 * A := by
    have h1 : B - B⁻¹ = t / B := by
      field_simp [hB_pos.ne']
      linarith [hB_sq]
    rw [h1, mul_pow, div_pow, hB_sq]
    field_simp [hA_pos.ne']
  have hsep_z := separation_prod_le hn z one_pos hz hB_gt
  have hsep_w := separation_prod_le hn w hA_pos hw_bdd hB_gt
  rw [ht_eq1, hB_sq] at hsep_z
  rw [ht_eq2, hB_sq] at hsep_w
  have hbound : P ^ 4 ≤ ((A ^ n - 1) ^ n) ^ 4 := by
    have hAinv_lt : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA
    have hfrac_nn : 0 ≤ (1 - (A⁻¹) ^ n) / (1 - A⁻¹) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) hAinv_lt.le)) (sub_nonneg.mpr hAinv_lt.le)
    have h1 := hP4.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsep_z (by positivity)) hsep_w
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hfrac_nn _))))
    have hJ : t * A ^ (n - 1) * ((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) = A ^ n - 1 := by
      have h1mAinv : 1 - A⁻¹ = t / A := by
        field_simp [hA_pos.ne']; linarith
      have h1mAn : 1 - (A⁻¹) ^ n = (A ^ n - 1) / A ^ n := by
        rw [inv_pow]
        field_simp [(pow_pos hA_pos n).ne']
      rw [h1mAinv, h1mAn]
      have hpow : A ^ (n - 1) * A = A ^ n := by
        cases n with
        | zero => omega
        | succ k => simp [pow_succ]
      field_simp [hA_pos.ne', ht.ne', (pow_pos hA_pos n).ne']
      rw [← hpow]; ring
    have hrhs : t ^ (4 * n) *
        ((1 ^ 2 * A) ^ (n * (n - 1)) * ((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) ^ (2 * n)) *
        ((A ^ 2 * A) ^ (n * (n - 1)) * ((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) ^ (2 * n)) =
        ((A ^ n - 1) ^ n) ^ 4 := by
      rw [← hJ]
      have hA4 : (1 ^ 2 * A) ^ (n * (n - 1)) * (A ^ 2 * A) ^ (n * (n - 1)) =
          (A ^ (n - 1)) ^ (4 * n) := by
        calc
          (1 ^ 2 * A) ^ (n * (n - 1)) * (A ^ 2 * A) ^ (n * (n - 1))
              = (A * A ^ 3) ^ (n * (n - 1)) := by rw [← mul_pow]; ring_nf
          _ = (A ^ 4) ^ (n * (n - 1)) := by ring_nf
          _ = A ^ ((n - 1) * (4 * n)) := by rw [← pow_mul]; congr 1; ring
          _ = (A ^ (n - 1)) ^ (4 * n) := by rw [pow_mul]
      calc
        t ^ (4 * n) *
            ((1 ^ 2 * A) ^ (n * (n - 1)) * ((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) ^ (2 * n)) *
            ((A ^ 2 * A) ^ (n * (n - 1)) * ((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) ^ (2 * n))
            = t ^ (4 * n) *
              ((1 ^ 2 * A) ^ (n * (n - 1)) * (A ^ 2 * A) ^ (n * (n - 1))) *
              (((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) ^ (2 * n) *
                ((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) ^ (2 * n)) := by ring
        _ = t ^ (4 * n) * (A ^ (n - 1)) ^ (4 * n) *
              ((1 - (A⁻¹) ^ n) / (1 - A⁻¹)) ^ (4 * n) := by
              rw [hA4, ← pow_add, show 2 * n + 2 * n = 4 * n by ring]
        _ = (t * A ^ (n - 1) * ((1 - (A⁻¹) ^ n) / (1 - A⁻¹))) ^ (4 * n) := by
              simp only [mul_pow]
        _ = ((t * A ^ (n - 1) * ((1 - (A⁻¹) ^ n) / (1 - A⁻¹))) ^ n) ^ 4 := by
              rw [← pow_mul, mul_comm n 4]
    rw [hrhs] at h1
    exact h1
  have hrhs_nn : 0 ≤ (A ^ n - 1) ^ n := by
    apply pow_nonneg
    have : 1 ≤ A ^ n := one_le_pow₀ hA.le
    linarith
  by_contra hlt
  push Not at hlt
  have h4 : ((A ^ n - 1) ^ n) ^ 4 < P ^ 4 := pow_lt_pow_left₀ hlt hrhs_nn (by norm_num)
  linarith

/-! ### Part 6: Inradius bound `2^(1/n) - 1 ≤ ρ z` (Corollary 2.4) -/

private lemma bddAbove_inradius_set {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    BddAbove {r : ℝ | ∃ c : ℂ, Metric.ball c r ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1}} := by
  refine ⟨4, ?_⟩
  rintro r ⟨c, hc⟩
  by_contra hr
  push Not at hr
  let u : ℂ := if c = 0 then 1 else ((‖c‖⁻¹ : ℝ) : ℂ) * c
  have hu1 : ‖u‖ = 1 := by
    by_cases hc0 : c = 0
    · simp [u, hc0]
    · simp only [u, hc0, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg c))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)
  let w : ℂ := c + (3 : ℂ) * u
  have hw_ball : w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : w - c = (3 : ℂ) * u := by simp [w]
    rw [this, norm_mul, hu1, mul_one]
    norm_num; linarith
  have hw_norm : 2 ≤ ‖w‖ := by
    by_cases hc0 : c = 0
    · simp [w, u, hc0]; norm_num
    · have hw_eq : w = ((‖c‖ + 3 : ℝ) : ℂ) * u := by
        simp only [w, u, hc0, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_ofNat, add_mul]
        congr 1
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc0),
          Complex.ofReal_one, one_mul]
      rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg c]),
        hu1, mul_one]
      linarith [norm_nonneg c]
  have hge1 : 1 ≤ ‖∏ i : Fin n, (w - z i)‖ := by
    rw [norm_prod]
    calc
      (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin n, ‖w - z i‖ := by
        apply prod_le_prod_real _ (fun _ _ => zero_le_one)
        intro i _
        have htri := norm_sub_norm_le w (z i)
        linarith [hz i]
  have hlt1 : ‖∏ i : Fin n, (w - z i)‖ < 1 := hc hw_ball
  linarith

private lemma two_rpow_sub_one_le_rho {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    (2 : ℝ) ^ ((n : ℝ)⁻¹) - 1 ≤ ρ z := by
  let T : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹) - 1
  have hT_pos : 0 < T := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ)⁻¹) :=
      Real.one_lt_rpow (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr hn))
    linarith
  have hex : ∃ i : Fin n, Metric.ball (z i) T ⊆ {w : ℂ | ‖∏ j, (w - z j)‖ < 1} := by
    by_contra hall
    push Not at hall
    have hbad : ∀ i : Fin n, ∃ w : ℂ, ‖w - z i‖ < T ∧ 1 ≤ ‖∏ j, (w - z j)‖ := by
      intro i
      obtain ⟨w, hw_ball, hw_ge⟩ := Set.not_subset.mp (hall i)
      rw [Metric.mem_ball, dist_eq_norm] at hw_ball
      exact ⟨w, hw_ball, not_lt.mp hw_ge⟩
    choose w hw_dist hw_ge using hbad
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i - z i‖) hne
    let t : ℝ := max (‖w i₀ - z i₀‖) (T / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hT_pos) (le_max_right _ _)
    have ht_lt : t < T := max_lt (hw_dist i₀) (half_lt_self hT_pos)
    have hw_le : ∀ i : Fin n, ‖w i - z i‖ ≤ t := fun i =>
      (hi₀_max i (Finset.mem_univ i)).trans (le_max_left _ _)
    have hmp := matched_product_ineq hn z w hz ht_pos hw_le
    have h1t_lt : (1 + t) ^ n < 2 := by
      have h1 : 1 + t < (2 : ℝ) ^ ((n : ℝ)⁻¹) := by linarith
      have h2 : (1 + t) ^ n < ((2 : ℝ) ^ ((n : ℝ)⁻¹)) ^ n :=
        pow_lt_pow_left₀ h1 (by linarith) (by omega)
      have h3 : ((2 : ℝ) ^ ((n : ℝ)⁻¹)) ^ n = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      linarith
    have hprod_ge : 1 ≤ ∏ i : Fin n, ‖∏ j : Fin n, (w i - z j)‖ := by
      calc
        (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∏ i : Fin n, ‖∏ j : Fin n, (w i - z j)‖ :=
          prod_le_prod_real _ (fun _ _ => zero_le_one) fun i _ => hw_ge i
    have h1t_nn : 0 ≤ (1 + t) ^ n - 1 := by
      have : 1 ≤ (1 + t) ^ n := one_le_pow₀ (by linarith)
      linarith
    have hlt1 : ((1 + t) ^ n - 1) ^ n < 1 :=
      pow_lt_one₀ h1t_nn (by linarith) (by omega)
    linarith
  obtain ⟨i, hi⟩ := hex
  exact le_csSup (bddAbove_inradius_set z hz) ⟨z i, hi⟩

private lemma log_two_div_le_rho {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    Real.log 2 / n ≤ ρ z := by
  have h1 := two_rpow_sub_one_le_rho hn z hz
  have h2 : Real.log 2 / n ≤ (2 : ℝ) ^ ((n : ℝ)⁻¹) - 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← div_eq_mul_inv]
    linarith [Real.add_one_le_exp (Real.log 2 / n)]
  exact h2.trans h1

end Helpers

/--
Let $f(z) = \prod_{i=1}^n (z - z_i) \in \mathbb{C}[z]$ with $\lvert z_i\rvert \le 1$ for all $i$.
Let $\rho(f)$ be the radius of the largest disc contained in $\{z : \lvert f(z)\rvert < 1\}$.
Is $\rho(f) \gg 1/n$?
-/
theorem erdos_1039 : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / n ≤ ρ z :=
  ⟨Real.log 2, Real.log_pos one_lt_two, fun _ hn z hz => log_two_div_le_rho hn z hz⟩

/-- Pommerenke [Po61]: $\rho(f) \ge \frac{1}{2en^2}$. -/
theorem erdos_1039.variants.pommerenke (n : ℕ) (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) : 1 / (2 * Real.exp 1 * n ^ 2) ≤ ρ z := by
  have hlog2 : 1 / (2 * Real.exp 1) ≤ Real.log 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) this
      simpa using h
    have h1 : 1 / (2 * Real.exp 1) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hle : 1 / (2 * Real.exp 1 * (n : ℝ) ^ 2) ≤ Real.log 2 / n := by
    calc
      1 / (2 * Real.exp 1 * (n : ℝ) ^ 2)
          = (1 / (2 * Real.exp 1)) / (n : ℝ) ^ 2 := by ring
      _ ≤ Real.log 2 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog2 (sq_nonneg _)
      _ ≤ Real.log 2 / n := by
        apply div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le hn_pos
        nlinarith
  exact hle.trans (log_two_div_le_rho hn z hz)

/-- Krishnapur, Lundberg and Ramachandran [KLR25]: $\rho(f) \gg \frac{1}{n\sqrt{\log n}}$. -/
theorem erdos_1039.variants.klr : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → c / (n * Real.sqrt (Real.log n)) ≤ ρ z := by
  refine ⟨Real.log 2 * Real.sqrt (Real.log 2),
    mul_pos (Real.log_pos one_lt_two) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)), ?_⟩
  intro n hn z hz
  have hn1 : 1 ≤ n := by omega
  have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hsqrt_le : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt hlog_le
  have hsqrt_pos : 0 < Real.sqrt (Real.log 2) :=
    Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  have hsqrt_n_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := lt_of_lt_of_le hsqrt_pos hsqrt_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hle : Real.log 2 * Real.sqrt (Real.log 2) / ((n : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≤
      Real.log 2 / n := by
    rw [div_le_div_iff₀ (mul_pos hn_pos hsqrt_n_pos) hn_pos]
    have hpos : 0 < Real.log 2 * (n : ℝ) := mul_pos (Real.log_pos one_lt_two) hn_pos
    nlinarith
  exact hle.trans (log_two_div_le_rho hn1 z hz)

end Erdos1039
