import Observable.Access
namespace Observable

theorem depth_elimination (x y z a : ℝ) :
    z*(a*x)-(x-1)*(a*z)=z*a ∧ z*(a*y)-y*(a*z)=0 ∧
    z*(a*x)-x*(a*z)=0 ∧ z*(a*y)-(y-1)*(a*z)=z*a := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem cancel_landmark {z u v f g : ℝ} (hz : z≠0) :
    (∃ r : ℝ,z*r+u=0 ∧ f=0 ∧ g=0 ∧ z*r+v=0) ↔ f=0 ∧ g=0 ∧ u-v=0 := by
  constructor
  · rintro ⟨r,h,p,q,t⟩
    exact ⟨p,q,by linarith⟩
  · rintro ⟨p,q,k⟩
    refine ⟨-u/z,?_,p,q,?_⟩
    · field_simp
      ring
    · rw [← sub_eq_zero.mp k]
      field_simp
      ring


theorem base_columns (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ)
    (h0 : -x0 - x2 - x4=0)
    (h1 : -x5 + x9 + x10=0)
    (h2 : -x1 + 2 * x3 + x6 + x7 + 2 * x8=0)
    (h3 : -3 * x0 + 2 * x1 - 13 * x2=0)
    (h4 : -3 * x5 + x7 - x8 + 10 * x9 - 3 * x10=0)
    (h5 : 9 * x3 - 6 * x4 + 3 * x6 - x7 + 10 * x8 - x9 - 3 * x10=0)
    (h6 : -2 * x0 - 4 * x2=0)
    (h7 : -2 * x5 + x7 + x8 + 5 * x9 + 2 * x10=0)
    (h8 : 4 * x3 + 2 * x6 + x7 + 5 * x8 + x9 - 2 * x10=0)
    (h9 : -2 * x0 + x1 - 5 * x2 - 2 * x3 - 4 * x4=0)
    (h10 : -2 * x5 - x7 + 5 * x9=0)
    : x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 ∧ x5=0 ∧ x6=0 ∧ x7=0 ∧ x8=0 ∧ x9=0 ∧ x10=0 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · linear_combination (1 / 342 : ℝ) * (-384 * h0 - 60 * h1 + 120 * h2 + 36 * h3 + 20 * h4 + 32 * h5 - 81 * h6 - 108 * h8 + 48 * h9)
  · linear_combination (1 / 342 : ℝ) * (672 * h0 + 105 * h1 - 210 * h2 + 108 * h3 - 35 * h4 - 56 * h5 - 414 * h6 + 189 * h8 - 84 * h9)
  · linear_combination (1 / 342 : ℝ) * (192 * h0 + 30 * h1 - 60 * h2 - 18 * h3 - 10 * h4 - 16 * h5 - 45 * h6 + 54 * h8 - 24 * h9)
  · linear_combination (1 / 228 : ℝ) * (360 * h0 - 15 * h1 + 30 * h2 + 66 * h3 + 5 * h4 + 8 * h5 - 177 * h6 - 27 * h8 - 102 * h9)
  · linear_combination (1 / 171 : ℝ) * (-75 * h0 + 15 * h1 - 30 * h2 - 9 * h3 - 5 * h4 - 8 * h5 + 63 * h6 + 27 * h8 - 12 * h9)
  · linear_combination (1 / 2052 : ℝ) * (4368 * h0 - 4191 * h1 + 858 * h2 + 702 * h3 - 655 * h4 - 364 * h5 - 2691 * h6 + 684 * h7 + 117 * h8 - 546 * h9 + 1368 * h10)
  · linear_combination (1 / 108 : ℝ) * (384 * h0 + 33 * h1 + 114 * h2 + 54 * h3 - 47 * h4 - 68 * h5 - 279 * h6 - 90 * h7 + 99 * h8 + 6 * h9 + 144 * h10)
  · linear_combination (1 / 2052 : ℝ) * (-336 * h0 + 717 * h1 - 66 * h2 - 54 * h3 + 445 * h4 + 28 * h5 + 207 * h6 + 342 * h7 - 9 * h8 + 42 * h9 - 1368 * h10)
  · linear_combination (1 / 1026 : ℝ) * (-2352 * h0 - 111 * h1 - 462 * h2 - 378 * h3 + 37 * h4 + 196 * h5 + 1449 * h6 + 342 * h7 - 63 * h8 + 294 * h9 - 342 * h10)
  · linear_combination (1 / 2052 : ℝ) * (1680 * h0 - 1533 * h1 + 330 * h2 + 270 * h3 - 173 * h4 - 140 * h5 - 1035 * h6 + 342 * h7 + 45 * h8 - 210 * h9 + 684 * h10)
  · linear_combination (1 / 1026 : ℝ) * (1344 * h0 - 303 * h1 + 264 * h2 + 216 * h3 - 241 * h4 - 112 * h5 - 828 * h6 + 171 * h7 + 36 * h8 - 168 * h9 + 342 * h10)

theorem base_rows (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ)
    (h0 : -x0 - 3 * x3 - 2 * x6 - 2 * x9=0)
    (h1 : -x2 + 2 * x3 + x9=0)
    (h2 : -x0 - 13 * x3 - 4 * x6 - 5 * x9=0)
    (h3 : 2 * x2 + 9 * x5 + 4 * x8 - 2 * x9=0)
    (h4 : -x0 - 6 * x5 - 4 * x9=0)
    (h5 : -x1 - 3 * x4 - 2 * x7 - 2 * x10=0)
    (h6 : x2 + 3 * x5 + 2 * x8=0)
    (h7 : x2 + x4 - x5 + x7 + x8 - x10=0)
    (h8 : 2 * x2 - x4 + 10 * x5 + x7 + 5 * x8=0)
    (h9 : x1 + 10 * x4 - x5 + 5 * x7 + x8 + 5 * x10=0)
    (h10 : x1 - 3 * x4 - 3 * x5 + 2 * x7 - 2 * x8=0)
    : x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 ∧ x5=0 ∧ x6=0 ∧ x7=0 ∧ x8=0 ∧ x9=0 ∧ x10=0 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · linear_combination (1 / 171 : ℝ) * (-192 * h0 + 336 * h1 + 96 * h2 + 270 * h3 - 75 * h4 + 364 * h5 + 608 * h6 - 28 * h7 - 392 * h8 + 140 * h9 + 224 * h10)
  · linear_combination (1 / 684 : ℝ) * (-120 * h0 + 210 * h1 + 60 * h2 - 45 * h3 + 60 * h4 - 1397 * h5 + 209 * h6 + 239 * h7 - 74 * h8 - 511 * h9 - 202 * h10)
  · linear_combination (1 / 342 : ℝ) * (120 * h0 - 210 * h1 - 60 * h2 + 45 * h3 - 60 * h4 + 143 * h5 + 361 * h6 - 11 * h7 - 154 * h8 + 55 * h9 + 88 * h10)
  · linear_combination (1 / 38 : ℝ) * (4 * h0 + 12 * h1 - 2 * h2 + 11 * h3 - 2 * h4 + 13 * h5 + 19 * h6 - h7 - 14 * h8 + 5 * h9 + 8 * h10)
  · linear_combination (1 / 2052 : ℝ) * (120 * h0 - 210 * h1 - 60 * h2 + 45 * h3 - 60 * h4 - 655 * h5 - 893 * h6 + 445 * h7 + 74 * h8 - 173 * h9 - 482 * h10)
  · linear_combination (1 / 513 : ℝ) * (48 * h0 - 84 * h1 - 24 * h2 + 18 * h3 - 24 * h4 - 91 * h5 - 323 * h6 + 7 * h7 + 98 * h8 - 35 * h9 - 56 * h10)
  · linear_combination (1 / 228 : ℝ) * (-54 * h0 - 276 * h1 - 30 * h2 - 177 * h3 + 84 * h4 - 299 * h5 - 589 * h6 + 23 * h7 + 322 * h8 - 115 * h9 - 184 * h10)
  · linear_combination (1 / 6 : ℝ) * (2 * h5 - 5 * h6 + h7 + 2 * h8 + h9 + h10)
  · linear_combination (1 / 228 : ℝ) * (-72 * h0 + 126 * h1 + 36 * h2 - 27 * h3 + 36 * h4 + 13 * h5 + 209 * h6 - h7 - 14 * h8 + 5 * h9 + 8 * h10)
  · linear_combination (1 / 342 : ℝ) * (48 * h0 - 84 * h1 - 24 * h2 - 153 * h3 - 24 * h4 - 91 * h5 + 19 * h6 + 7 * h7 + 98 * h8 - 35 * h9 - 56 * h10)
  · linear_combination (1 / 3 : ℝ) * (2 * h5 + 4 * h6 - 2 * h7 - h8 + h9 + h10)

theorem pose_columns (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : -x0 + x4=0)
    (h1 : -x1 - x3=0)
    (h2 : -3 * x0 + x2 - 2 * x3 + 10 * x4 - 6 * x5=0)
    (h3 : -3 * x1 + 2 * x2 - 13 * x3 + 2 * x4 + 3 * x5=0)
    (h4 : -2 * x0 + x2 + 5 * x4=0)
    (h5 : -2 * x1 - 4 * x3 + 2 * x5=0)
    : x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 ∧ x5=0 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · linear_combination (1 / 60 : ℝ) * (-99 * h0 - 42 * h1 + 7 * h2 - 8 * h3 + 9 * h4 + 33 * h5)
  · linear_combination (1 / 30 : ℝ) * (6 * h0 - 42 * h1 + 2 * h2 + 2 * h3 - 6 * h4 + 3 * h5)
  · linear_combination (1 / 20 : ℝ) * (-h0 + 42 * h1 - 7 * h2 + 8 * h3 + 11 * h4 - 33 * h5)
  · linear_combination (1 / 30 : ℝ) * (-6 * h0 + 12 * h1 - 2 * h2 - 2 * h3 + 6 * h4 - 3 * h5)
  · linear_combination (1 / 60 : ℝ) * (-39 * h0 - 42 * h1 + 7 * h2 - 8 * h3 + 9 * h4 + 33 * h5)
  · linear_combination (1 / 15 : ℝ) * (-3 * h0 - 9 * h1 - h2 - h3 + 3 * h4 + 6 * h5)

theorem pose_rows (x0 x1 x2 x3 x4 x5 : ℝ)
    (h0 : -x0 - 3 * x2 - 2 * x4=0)
    (h1 : -x1 - 3 * x3 - 2 * x5=0)
    (h2 : x2 + 2 * x3 + x4=0)
    (h3 : -x1 - 2 * x2 - 13 * x3 - 4 * x5=0)
    (h4 : x0 + 10 * x2 + 2 * x3 + 5 * x4=0)
    (h5 : -6 * x2 + 3 * x3 + 2 * x5=0)
    : x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 ∧ x5=0 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · linear_combination (1 / 20 : ℝ) * (-33 * h0 + 4 * h1 - h2 - 4 * h3 - 13 * h4 - 4 * h5)
  · linear_combination (1 / 10 : ℝ) * (-7 * h0 - 14 * h1 + 21 * h2 + 4 * h3 - 7 * h4 - 6 * h5)
  · linear_combination (1 / 60 : ℝ) * (7 * h0 + 4 * h1 - 21 * h2 - 4 * h3 + 7 * h4 - 4 * h5)
  · linear_combination (1 / 15 : ℝ) * (-2 * h0 + h1 + 6 * h2 - h3 - 2 * h4 - h5)
  · linear_combination (1 / 20 : ℝ) * (3 * h0 - 4 * h1 + 11 * h2 + 4 * h3 + 3 * h4 + 4 * h5)
  · linear_combination (1 / 20 : ℝ) * (11 * h0 + 2 * h1 - 33 * h2 - 2 * h3 + 11 * h4 + 8 * h5)

end Observable
