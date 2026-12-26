# Observation-Space Geometry · Lean 4 证明索引

2026 年 12 月 27 日　|　OSGF 版　|　Lean 4.26.0 与 mathlib v4.26.0

[论文](Observation-Space-Geometry.pdf)共 63 页。第 1–41 页包括标题页、正文和结论，第 42–43 页为参考文献，第 44–63 页为附录。正文 44 条结果与附录 29 条结果按本版出现顺序排列。上一版指提交 8c45954 中的 62 页论文。

第 14 章从速度方程和反馈律推出 OSGF 的右端。新增第 14.1–14.3 条，给出进度投影、单方向收益和共轭子空间的能量恒等式，见 [OSGF.lean](formal/OSGF.lean)。原有可见场景下降定理移到第 14.4 条，适用于该节定义的受保护更新。浮点程序、预条件器的实现、计时和任意非线性问题的全局收敛均不在这些形式化结论之内。

本版保留前 70 个固定序号，对新增结果使用 71–73。原有 774 个 Lean 源文件未变。此次复用已有编译模块，编译新增模块并重新查询所有声明及依赖。六份公理记录覆盖 4,121 个不同的定理和引理，只出现 propext、Classical.choice、Quot.sound。完整查询方式见 [formal](formal/README.md) 和 [checks](checks/README.md)。

## 新旧编号对照

| 本版编号 | 页码 | 结果 | 上一版编号 | 固定序号 |
| --- | ---: | --- | --- | ---: |
| 2.1 | 3 | Local description of the observation set | 2.1 | 1 |
| 2.2 | 4 | Local quadratic equations on every finite graph | 2.2 | 3 |
| 2.3 | 5 | Constrained quotient on constant-rank strata | 2.3 | 9 |
| 3.1 | 6 | Oriented coordinates on the rigid-motion quotient | 3.1 | 2 |
| 3.2 | 6 | Local constraint on a three-view block | 3.2 | 5 |
| 3.3 | 6 | Generation of the conormal space by three-view constraints | 3.3 | 6 |
| 3.4 | 7 | Failure of bounded tests on sparse observation rings | 3.4 | 7 |
| 3.5 | 7 | Orthogonal projection onto the image tangent space | 3.5 | 52 |
| 4.1 | 9 | Endpoint loss along a stationary reconstruction | 4.1 | 39 |
| 4.2 | 10 | Normal acceleration | 4.2 | 54 |
| 4.3 | 10 | State acceleration at a realizable target | 4.3 | 41 |
| 5.1 | 11 | Loss across arbitrary selections | 5.1 | 40 |
| 6.1 | 14 | One-sided regularization | 6.1 | 12 |
| 6.2 | 14 | Composition of limiting values | 6.2 | 13 |
| 6.4 | 14 | Recovery of an attained minimum by contact | 6.4 | 14 |
| 6.5 | 15 | Two continuation equivalences | 6.5 | 15 |
| 6.6 | 15 | Rigidity of the test | 6.6 | 16 |
| 6.7 | 16 | Profile in the full boundary space | 6.7 | 17 |
| 7.1 | 17 | Constant mixed rank | 7.1 | 30 |
| 7.2 | 18 | Interior dual coordinates | 7.2 | 32 |
| 7.3 | 19 | Complete observation law | 7.3 | 33 |
| 7.4 | 20 | Rank at the reference | 7.4 | 34 |
| 8.1 | 23 | Transport of path energy | 8.1 | 43 |
| 8.2 | 23 | Elimination commutes with moving anchors | 8.2 | 44 |
| 9.1 | 25 | Optimal compression for a prescribed family | 9.1 | 46 |
| 9.2 | 26 | Spectral residual of a restricted response | 9.2 | 48 |
| 10.1 | 27 | Orthogonally allocated pairs | 10.1 | 47 |
| 10.2 | 28 | Sharp energy recovery from a preconditioned residual | 10.2 | 49 |
| 10.3 | 28 | Energy recovery on a local stationary graph | 10.3 | 51 |
| 10.4 | 29 | Integrated shortfall | 10.4 | 50 |
| 11.1 | 30 | Point elimination by differences | 11.1 | 64 |
| 11.2 | 31 | Complementary energy on the edges | 11.2 | 65 |
| 11.3 | 31 | Rank across an edge partition | 11.3 | 70 |
| 12.1 | 32 | Finite reprojection identity for rank-six edge stresses | 12.1 | 66 |
| 12.2 | 33 | Contraction with an equilibrated force | 12.2 | 68 |
| 13.1 | 34 | Positive-depth basin | 13.1 | 55 |
| 13.2 | 34 | Tangent preservation under relative retraction | 13.2 | 53 |
| 13.3 | 35 | Two-sided test | 13.3 | 56 |
| 13.4 | 35 | Sufficient interval for strict descent | 13.4 | 57 |
| 13.5 | 35 | Sublevel convergence | 13.5 | 60 |
| 14.1 | 37 | Projected progress and endpoint descent | 新增 | 71 |
| 14.2 | 37 | Optimal gain along one direction | 新增 | 72 |
| 14.3 | 37 | Target energy in a conjugate subspace | 新增 | 73 |
| 14.4 | 39 | Monotone descent on visible scenes | 14.1 | 63 |
| A.1 | 44 | Localization | A.1 | 4 |
| A.2 | 44 | Positive eigenvector test | A.2 | 8 |
| A.3 | 44 | Cyclic consistency of six-ray observations | A.3 | 10 |
| A.4 | 45 | Dual characterization of box infeasibility | A.4 | 11 |
| B.1 | 46 | Dimension of the one-dimensional family | B.1 | 18 |
| B.2 | 48 | Elimination of four pixel corrections | B.2 | 19 |
| B.3 | 48 | Harmonic basis for branch numerators | B.3 | 20 |
| B.4 | 49 | Coefficient rules | B.4 | 21 |
| B.5 | 49 | Rational merge | B.5 | 22 |
| B.6 | 50 | Two charts in each camera order | B.6 | 23 |
| B.7 | 51 | Endpoint bound | B.7 | 24 |
| B.8 | 51 | Uniform ratio grid | B.8 | 25 |
| B.9 | 52 | Selection on five pose coordinates | B.9 | 26 |
| C.1 | 53 | Conditional minimum at prescribed depths | C.1 | 27 |
| C.2 | 54 | Regular three-view obstruction | C.2 | 28 |
| C.3 | 55 | No fixed size semidefinite lift | C.3 | 29 |
| C.4 | 56 | Exact rank on a smooth box | C.4 | 31 |
| D.1 | 56 | Normalized winning graph | D.1 | 35 |
| D.2 | 57 | Generic dimension of the quotient | D.2 | 36 |
| D.3 | 58 | Finite polynomial certificates on a regular chain | D.3 | 37 |
| D.4 | 59 | Denominator truncation | D.4 | 38 |
| E.1 | 59 | Covariant defect | E.1 | 42 |
| E.2 | 60 | Closure of the mixed form | E.2 | 45 |
| F.1 | 61 | Local radius recursion | F.1 | 58 |
| F.2 | 62 | Defect bounds for a fixed track family | F.2 | 59 |
| F.3 | 62 | Conditional local order | F.3 | 61 |
| F.4 | 62 | Axis recovery | F.4 | 62 |
| F.5 | 63 | Sufficient window test | F.5 | 67 |
| F.6 | 63 | Asymptotic correction at small residuals | F.6 | 69 |

## 形式化中采用的等价表述

| 序号 | Lean 中的推导 |
| --- | --- |
| 4、7 | 用四元数图册和树上的生成元传播证明局部化。稀疏反例用三视图四点单元组成环，检验任意给定的相机数上限。 |
| 8、9 | 从相机中心、正深度点和原始像素推到最高特征空间。一般图另从循环基出发，验证行选择、可行集和下确界。 |
| 22 | 从单个基函数的乘积展开和显式补零推出系数乘法规则。两个分母各自保留正性条件，隐藏变量时对所有条件使用同一状态。 |
| 26、27 | 第 26 条用四元数多项式给出每区 1,024 项的张成列表，满足 8,085 项上界。这里没有逐步复现球谐展开。第 27 条给出算术和比较决策树，在相机数 k ≥ 3 时使用至多 14,000 k 次操作。 |
| 28、29 | 从物理三视图族构造独立响应。用实公式消元和代数独立性处理有限参数解码及半正定提升，包含下确界未取到的情况。 |
| 30 | 使用局部逆和两次等值集分解证明混合导数常秩下的极小表示，另证唯一性、正定性和维数界。 |
| 33、34 | 由正深度下确界回到实际的光滑驻点，再证明混合秩和链宽。单侧只有一两个点时，用扰动和径向行的缩放极限处理。 |
| 42 | 先对带指数权重的积分算子证明压缩性，再构造平行输运标架并推导积分公式。 |

## 复核方法

1. 在仓库根目录执行 `python3 verify.py`，核对 73 条陈述的原文散列、编号、页码、声明、保存的公理查询结果。此命令不启动 Lean。
2. 在 `formal` 目录运行 `lake update` 和 `lake exe cache get` 准备依赖。已有匹配环境时，可直接将 `MATHLIB_LEAN_PATH` 设为包含 mathlib 及其依赖的绝对搜索路径。
3. 返回根目录执行 `sh formal/check.sh`。默认从空临时目录重新编译，并逐字节比对六份公理记录。若需重排预印本，执行 `sh paper/build.sh`，随后检查页码变化。

逐条核对时，先从 `docs/coverage.tsv` 找出该条的全部声明，再用 `docs/theorems.tsv` 定位到 `formal/` 下的源文件与行号。查阅定理时应同时阅读其定义、量词范围、正深度条件及退化分支。下文的入口是阅读起点，有些条目需要合并阅读其后的声明。

`docs/locked.tsv` 保存原陈述正文的 SHA-256。核对范围是每个带编号的定理、命题、引理或推论中标签之后的正文，标题、证明和排版可调整。散列用于确认陈述未被改写。Lean 内核检查形式化陈述及其证明，英文与 Lean 的语义对应由逐条审阅判断。文中未编号的讨论、C++ 浮点实现及实验速度不在该结论内。KITTI 与 BAL 的计时范围见论文第 15 章。

## 逐条证明索引

### 1　Local description of the observation set

**本版 2.1，第 3 页**　·　上一版 2.1，第 3 页　·　原编号 1.1

任意缺测图有线性规模的精确二次提升。对完全可见的规范化标定模型，证明有限检验同时非零在可见域相对开且稠密，并给出局部像、余维和仅依赖三台相机四条轨迹的余法向基。

入口 [OSG.Scalars.finite_graph](formal/OSGFull/Atlas.lean#L104)。

关联声明　`OSG.SmoothImage.smooth_law`、`OSG.SmoothImage.generic_analytic`、`OSG.SmoothImage.analytic_chart`、`OSG.Visible.local_law`、`OSG.Visible.codimension`、`OSG.Visible.generic_local`、`OSG.LocalFamily.chart_branch`、`OSG.LocalFamily.dimension`、`OSG.LocalFamily.chart_completion`、`OSG.Chains.quadratic`、`ObsGeom.local_image`、`ObsGeom.normal_count`。

### 3　Local quadratic equations on every finite graph

**本版 2.2，第 4 页**　·　上一版 2.2，第 4 页　·　原编号 2.3

从任意满射相机及点标号构造两族链。逐行定义二次式，证明全部解等价、113q 上界、联接数与每项至多四条边。

入口 [OSG.Scalars.finite_graph](formal/OSGFull/Atlas.lean#L104)。

关联声明　`OSG.Scalars.system`、`OSG.Scalars.deg`、`OSG.Scalars.equation_count`、`OSG.Scalars.incident`、`OSG.Chains.quadratic`、`ObsGeom.quadratic_pinhole`。

### 9　Constrained quotient on constant-rank strata

**本版 2.3，第 5 页**　·　上一版 2.3，第 5 页　·　原编号 4.2

从原始相机图构造循环基，证明正深度图像等于所有相容切片的并，并验证删除相关行保持可行集。独立行的 Gram 行列式和增广矩阵由 Cauchy–Binet 展开。证明增广子式对右端线性，从任意相容独立切片取下确界，包括秩零情形。

入口 [OSG.Cycle.graph](formal/OSGFull/CycleProfile.lean#L56)。

关联声明　`OSG.Cycle.image_costs`、`OSG.Cycle.all_slices`、`OSG.Cycle.minimum`、`OSG.Cycle.zero`、`OSG.Cycle.union`、`OSG.Cycle.fixed_slice`、`OSG.Cycle.compatible`、`OSG.Cycle.recover`、`OSG.Cycle.choose_rows`、`OSG.Cycle.rank_test`、`OSG.Cycle.physical`、`OSG.Cycle.physical_union`、`OSG.Cycle.integrate`、`OSG.Cycle.exists_basis`、`OSG.Cycle.count_formula`、`OSG.Minors.project`、`OSG.Minors.binet`、`OSG.Minors.add_one`、`OSG.Minors.linear`、`OSG.Minors.all_slices`、`OSG.Minors.empty_rows`、`ObsGeom.det_affine_min`、`ObsGeom.det_residual`、`ObsGeom.affine_fiber_iff`。

### 2　Oriented coordinates on the rigid-motion quotient

**本版 3.1，第 6 页**　·　上一版 3.1，第 5 页　·　原编号 2.2

从三个锚点和任意有限个附加点构造原始形状坐标。利用标架 Gram 恒等式与 Cayley 旋转曲线证明微分的核为刚体运动像，秩零化度公式给出 3k−6。

入口 [OSG.Shape.orbit](formal/OSGFull/ShapeDifferential.lean#L52)。

关联声明　`OSG.Shape.smooth`、`OSG.Shape.from_kernel`、`OSG.Shape.kernel`、`OSG.Shape.dimension`、`ObsGeom.shape_iff_rigid`、`ObsGeom.camera_iff_shape`。

### 5　Local constraint on a three-view block

**本版 3.2，第 6 页**　·　上一版 3.2，第 6 页　·　原编号 3.1

三视图四点的实际 24 个像素坐标、12 个对数深度和 12 个形状差。证明与正旋转、平移的相容条件等价，推出尺度不变性与光滑性。由秩 11 和 12 构造在同一邻域内解析的局部方程及全部非零法向。

入口 [OSG.SmoothImage.local_equation](formal/OSGFull/SmoothImageScalar.lean#L119)。

关联声明　`OSG.SmoothImage.analytic_hypersurface`、`OSG.SmoothImage.f_analytic`、`OSG.SmoothImage.shape_analytic`、`OSG.SmoothImage.cloud_analytic`、`OSG.Four.local_equation`、`OSG.Four.six`、`OSG.Four.lift`、`OSG.Four.scale`、`OSG.Four.scaling`、`OSG.Four.f_smooth`、`OSG.Four.regular_open`、`OSG.Border.hypersurface`、`OSG.Border.invertible`、`OSG.Border.vertical`、`OSG.Border.left_kernel`、`OSG.Border.normal_nonzero`、`ObsGeom.local_image`、`ObsGeom.one_normal`。

### 6　Generation of the conormal space by three-view constraints

**本版 3.3，第 6 页**　·　上一版 3.3，第 6 页　·　原编号 3.2

在正深度域内构造规范化解析路径。内核核验固定场景的四个带边矩阵及八个锚点，任意复制和重标记后推出相对开稠密。由实际 Cayley 参数图的浸入、支持、局部零集与对偶空间证明结论。非零性使用等价带边矩阵证书，未声称逐个核验表中归一化数值。

入口 [OSG.SmoothImage.smooth_law](formal/OSGFull/SmoothImageLaw.lean#L59)。

关联声明　`OSG.SmoothImage.generic_analytic`、`OSG.SmoothImage.analytic_chart`、`OSG.SmoothImage.analytic_branch`、`OSG.SmoothImage.analytic_system`、`OSG.SmoothImage.analytic_family`、`OSG.SmoothImage.submersion_near`、`OSG.SmoothImage.local_equation`、`OSG.Visible.local_law`、`OSG.Visible.generic_local`、`OSG.Visible.near_tests`、`OSG.Visible.dense_of_witness`、`OSG.Visible.deformation`、`OSG.Visible.camera`、`OSG.Visible.raise_depth`、`OSG.Visible.path`、`OSG.LocalFamily.all_checks`、`OSG.LocalFamily.anchors`、`OSG.LocalFamily.determinant_of_certificate`、`OSG.LocalFamily.verifiedSeed`、`OSG.LocalFamily.verifiedView`、`OSG.LocalFamily.verifiedTrack`、`OSG.LocalFamily.verifiedEdge`、`OSG.LocalFamily.transfer`、`OSG.LocalFamily.chart_branch`、`OSG.LocalFamily.chart_normalized`、`OSG.LocalFamily.chart_immersive`、`OSG.LocalFamily.params_dim`、`OSG.LocalFamily.branch`、`OSG.LocalFamily.checked`、`OSG.LocalFamily.spanning`、`OSG.LocalFamily.triangular`、`OSG.LocalFamily.immersion`、`OSG.LocalFamily.restore_scene`、`OSG.LocalFamily.chart_completion`、`ObsGeom.tile_rank`、`ObsGeom.glue_dimension`、`ObsGeom.local_image`。

### 7　Failure of bounded tests on sparse observation rings

**本版 3.4，第 7 页**　·　上一版 3.4，第 7 页　·　原编号 3.3

对任意相机数上限构造由三视图四点单元组成的稀疏环。在实际投影的常秩可见邻域内扰动单个接头，利用相对旋转的局部唯一性证明无法闭环。任意只读有限上限内相机的数据都有一段未读，沿缺口两侧旋转真实场景即可补全。结论覆盖任意多个谓词与任意小邻域。此构造证明原命题，不使用正文五点例子的特定行列式。

入口 [OSG.Wheel.unbounded](formal/OSGFull/WheelObstruction.lean#L52)。

关联声明　`OSG.Wheel.sparse`、`OSG.Wheel.around`、`OSG.Wheel.regular_near`、`OSG.Wheel.conflict`、`OSG.Wheel.unused`、`OSG.Wheel.excluded`、`OSG.Wheel.obstruction`、`OSG.Wheel.cycle`、`OSG.Wheel.lift_agrees`、`OSG.Wheel.fill`、`OSG.Wheel.limit`、`OSG.Wheel.preserved`、`OSG.Wheel.initial_part`、`OSG.Wheel.photos_smooth`、`OSG.Wheel.rotV_right`、`OSG.Segment.identifiable`、`OSG.Segment.rotations_identified`、`ObsGeom.loop_rank`、`ObsGeom.local_test_trivial`。

### 52　Orthogonal projection onto the image tangent space

**本版 3.5，第 7 页**　·　上一版 3.5，第 7 页　·　原编号 28.1

在命题指定的正则分支上，由标定场景、锚点和局部法向得到加权投影、残差张成与最小二乘解。

入口 [OSG.LocalFamily.calibrated_fit](formal/OSGFull/LocalFit.lean#L97)。

关联声明　`OSG.LocalFamily.projection_fit`、`OSG.LocalFamily.coordinate_fit`、`OSG.LocalFamily.residual_span`、`OSG.LocalFamily.branch`、`ObsGeom.gn_step`、`OSG.Curvature.projected`。

### 39　Endpoint loss along a stationary reconstruction

**本版 4.1，第 9 页**　·　上一版 4.1，第 9 页　·　原编号 20.1

从观测映射与正定驻点构造局部唯一的驻点图及严格极小性。另由初始满秩推出分支起点，并沿支路证明速度、损失率和单调性。

入口 [OSG.Flow.positive_graph](formal/OSGFull/Velocity.lean#L36)。

关联声明　`OSG.Flow.initial_graph`、`OSG.Flow.arc_rate`、`OSG.Flow.monotone_branch`、`OSG.Flow.local_minimum`、`OSG.Flow.regular`、`OSG.Flow.law`、`OSG.Path.descent`。

### 54　Normal acceleration

**本版 4.2，第 10 页**　·　上一版 4.2，第 10 页　·　原编号 29.2

由浸入及任意二次可微曲线导出正交投影与法向加速度公式，覆盖两种试探曲线。

入口 [OSG.Flow.normal_acceleration](formal/OSGFull/Acceleration.lean#L31)。

关联声明　`OSG.Flow.curve_acceleration`、`OSG.Flow.start`、`OSG.Curvature.split`。

### 41　State acceleration at a realizable target

**本版 4.3，第 10 页**　·　上一版 4.3，第 10 页　·　原编号 21.1

在先前加速度与形算子配对的证明上增加对复合曲线的二次求导以及投影构造。

入口 [OSG.Flow.curve_acceleration](formal/OSGFull/Acceleration.lean#L10)。

关联声明　`OSG.Flow.normal_acceleration`、`OSG.Flow.start`、`OSG.Flow.acceleration`、`OSG.Curvature.shape`。

### 40　Loss across arbitrary selections

**本版 5.1，第 11 页**　·　上一版 5.1，第 11 页　·　原编号 20.2

从任意可达的全局最优选择推出单调性、双端不等式与所有带标记分割的 ε–δ 极限。

入口 [OSG.Envelope.selected_bound](formal/OSGPath/Stieltjes.lean#L13)。

关联声明　`OSG.Envelope.stieltjes`。

### 12　One-sided regularization

**本版 6.1，第 14 页**　·　上一版 6.1，第 14 页　·　原编号 6.1

用可取正无穷的非负扩展实数处理任意开集，包括空集和无穷下确界。

入口 [OSG.Values.one_side](formal/OSGPath/Boundary.lean#L42)。

### 13　Composition of limiting values

**本版 6.2，第 14 页**　·　上一版 6.2，第 14 页　·　原编号 6.2

在固定私有见证的开域上由代价连续性推出上半连续，进而得到合并和隐藏的极限值。

入口 [OSG.Contact.merged_values](formal/OSGFull/Merge.lean#L38)。

关联声明　`OSG.Contact.hidden_value`、`OSG.Values.merged`、`OSG.Values.composition`。

### 14　Recovery of an attained minimum by contact

**本版 6.4，第 14 页**　·　上一版 6.4，第 14 页　·　原编号 6.4

以严格下水平集刻画有限函数值，在开域上构造光滑支撑与取到值的见证，证明相交、全体获胜者和隐藏规则。

入口 [OSG.Contact.union](formal/OSGFull/Contact.lean#L37)。

关联声明　`OSG.Contact.contact_value`、`OSG.Contact.winners`、`OSG.Contact.hidden`、`ObsGeom.bc_touch_prod`、`ObsGeom.bc_win_touch`、`ObsGeom.bc_touch_lower`。

### 15　Two continuation equivalences

**本版 6.5，第 15 页**　·　上一版 6.5，第 15 页　·　原编号 7.1

从单份测试变量沿像误差归零序列收敛、微分单射及二阶光滑性推出无偏副本读取下确界，偏置副本暴露接触。证明严格阈值与最优边界的两个方向。已对任意边界构造双参考观测并证明解析重建。任意图用公开和私有相机、点标签以及真实像素表示。每个测试块双向打包为普通观测图，证明两种延续等价和全部最优边界的确定性。下确界以严格实数阈值表述，包含不可行情形。

入口 [OSG.Exposure.minimality](formal/OSGFull/ExposureComplete.lean#L17)。

关联声明　`OSG.Exposure.finite_tests`、`OSG.Exposure.graph_criterion`、`OSG.Exposure.value_criterion`、`OSG.Exposure.pair_criterion`、`OSG.Exposure.equal_query`、`OSG.Exposure.equal_winners`、`OSG.Probe.region_physical`、`OSG.Probe.block_iff`、`OSG.Probe.packed_cost`、`OSG.Probe.packed_legal`、`OSG.Probe.pack_unpack`、`OSG.Probe.match_gauge`、`OSG.Probe.readout_exists`、`OSG.Exposure.Test.force`、`OSG.Exposure.get_contacts`、`OSG.Exposure.get_values`、`OSG.Exposure.determined`、`OSG.Probe.construct`、`OSG.Probe.references_exist`、`OSG.Probe.points_in_open`、`OSG.Probe.physical_inverse`、`OSG.Probe.physical_analytic_inverse`、`OSG.Probe.index_count`、`OSG.Exposure.contacts`、`OSG.Exposure.read_all`、`OSG.Exposure.winning_sets`、`OSG.Exposure.Test.separate`、`OSG.Exposure.Test.read`、`OSG.Exposure.Test.focus`、`OSG.Exposure.Test.support`、`OSG.Exposure.expose`、`OSG.Exposure.expose_one`、`OSG.Exposure.minorant`、`OSG.Exposure.coercive`、`OSG.Exposure.uniform`、`OSG.Exposure.identical`、`OSG.Contact.contact_value`、`ObsGeom.bm_minimal`、`ObsGeom.bm_exist_distinguish`。

### 16　Rigidity of the test

**本版 6.6，第 15 页**　·　上一版 6.6，第 15 页　·　原编号 7.2

从任意首参考系的普通正深度观测出发。八行独立与点离开基线给出单对可微左逆；两个参考系交会恢复边界相机、点及各对私有点。实际总误差趋零推出首参考姿态和基线长度归一化后整场景收敛；固定规范下的微分在物理切向量上单射。

入口 [OSG.Probe.physical_convergence](formal/OSGFull/ProbeAbsolute.lean#L69)。

关联声明　`OSG.Probe.convergence`、`OSG.Probe.zero_velocity`、`OSG.Probe.image_injective`、`OSG.Probe.world_inverse`、`OSG.Probe.parts_inverse`、`OSG.Probe.body_join`、`OSG.Probe.land_join`、`OSG.Probe.target_separated`、`OSG.Probe.total_limit`、`OSG.Probe.calibrated_inverse`、`OSG.Probe.convergence_eight`、`OSG.Probe.injective_eight`、`OSG.Probe.chart_of_eight`、`OSG.Probe.direction_eq`、`OSG.Probe.orient_eq`、`OSG.Probe.depths_eq`、`OSG.Probe.eight_of_independent`、`OSG.Probe.row_completion`、`OSG.Probe.measurement_count`、`ObsGeom.bp_eight`、`ObsGeom.bp_signs`、`ObsGeom.bp_loop`。

### 17　Profile in the full boundary space

**本版 6.7，第 16 页**　·　上一版 6.7，第 16 页　·　原编号 8.1

在两台相机完整位姿和真实可见点上，用严格分离平面排除低成本邻域。证明有限独立轨迹的普通及下半连续下确界相等，且取到当且仅当所有阈值均严格大于 s。

入口 [OSG.Hinge.full_profile](formal/OSGFull/HingeProfile.lean#L56)。

关联声明　`OSG.Hinge.attained`、`OSG.Hinge.approached`、`OSG.Hinge.closed_bound`、`OSG.Hinge.stable`、`OSG.Hinge.sided`、`OSG.Hinge.realize`、`OSG.Hinge.horizontal`、`OSG.Hinge.lower`、`OSG.Hinge.exact_iff`、`ObsGeom.bh_value`、`ObsGeom.bh_limit`。

### 30　Constant mixed rank

**本版 7.1，第 17 页**　·　上一版 7.1，第 17 页　·　原编号 14.1

以局部逆和两次等值集分解代替预辛达布定理，证明常秩推出光滑极小表示与一致正定、唯一内点极小，两种最少项数的同阶界及零秩结论。下界只用一个内点。

入口 [OSG.Normal.constant_mixed_rank](formal/OSGFull/NormalGlue.lean#L62)。

关联声明　`OSG.Normal.stationary_form`、`OSG.Normal.normal_count`、`OSG.Normal.left_hessian`、`OSG.Normal.vertical`、`OSG.Normal.station`、`OSG.Normal.left_near`、`OSG.Normal.right`、`OSG.Normal.left_diff`、`OSG.Normal.label_diff`、`OSG.Normal.compressed_diff`、`OSG.MixedBound.lower`、`OSG.MixedBound.upper`、`OSG.Normal.compression`、`OSG.Normal.slice`、`OSG.Normal.annihilate`、`OSG.Normal.fiber`、`OSG.Normal.retraction`、`OSG.Normal.inverse`、`CutRank.form_block`、`CutRank.positive_latent`。

### 32　Interior dual coordinates

**本版 7.2，第 18 页**　·　上一版 7.2，第 18 页　·　原编号 14.3

在紧凸盒上由正定 Hessian 证明最优点唯一、连续及内部的逆导数。由真实最大值定义推导梯度和 Hessian，再由分离二次项的混合导数为零及矩阵乘积推出普通矩阵秩一致。

入口 [OSG.Leg.coordinates](formal/OSGFull/LegRank.lean#L34)。

关联声明　`OSG.Leg.mixed`、`OSG.Leg.block_rank`、`OSG.Leg.at_interior`、`OSG.Leg.curvature`、`OSG.Leg.envelope`、`OSG.Leg.inverse`、`OSG.Leg.stable`、`OSG.Leg.unique`、`OSG.Leg.station`、`OSG.Leg.minimizers`、`CutRank.saddle_bounds`、`CutRank.block_inverse_rank`。

### 33　Complete observation law

**本版 7.3，第 19 页**　·　上一版 7.3，第 19 页　·　原编号 15.1

真实正深度代价的全局局部化、光滑性及由切分秩到链宽的下界已核验。剖面代价与对偶代价已有共享点表示和两种上界。由微小相机位移与径向行的缩放极限处理单机侧仅一、二点的例外，再由真实混合秩见证推出双边和单边计数。任意顺序允许各边宽度不同。对偶二次项按每台相机独立选取足够大的各向同性曲率。

入口 [OSG.RefRank.complete_observation_law](formal/OSGFull/RefRankLaw.lean#L14)。

关联声明　`OSG.RefRank.visible_law`、`OSG.RefRank.observation`、`OSG.RefRank.observation_large`、`OSG.RefRank.witnesses`、`OSG.RefRank.Profile.transfer`、`OSG.RefRank.Profile.surj_near`、`OSG.RefRank.perturb`、`OSG.RefRank.Profile.saturated`、`OSG.RefRank.normalized_limit`、`OSG.RefRank.Profile.realize`、`OSG.RefRank.track_identity`、`OSG.RefRank.latent`、`OSG.Train.complete`、`OSG.Train.Complete.standard`、`OSG.Train.bond_counts`、`OSG.Slot.transfer`、`OSG.RefRank.physical_smooth`、`OSG.RefRank.physical_selection`、`OSG.RefRank.physical_major`、`OSG.RefRank.localize`、`OSG.Slot.upper`、`OSG.Train.upper`、`OSG.Train.Latent.shared`、`OSG.Train.transfer`、`OSG.RefRank.valid_near`、`OSG.RefRank.loss_smooth`、`OSG.Train.model_lower`、`OSG.Train.cut_lower`、`OSG.Train.Model.cut`、`CutRank.paired_saturation`、`CutRank.clean_saturation`。

### 34　Rank at the reference

**本版 7.4，第 20 页**　·　上一版 7.4，第 20 页　·　原编号 15.2

任意相机数和点数的特征块达到三项维数界，同时给出全部切分的 Schur 块泛型证书。用两条非平行射线定位所有小损失点，将正深度全局下确界接入隐式驻点和真实相机剖面二阶导数。

入口 [OSG.RefRank.proposition](formal/OSGFull/RefRankComplete.lean#L34)。

关联声明　`OSG.RefRank.proposition_parallel`、`OSG.RefRank.proposition_visible`、`OSG.RefRank.track_identity`、`OSG.RefRank.profile_rank`、`OSG.RefRank.profile_schur`、`OSG.RefRank.Profile.solve`、`OSG.RefRank.Profile.reduced`、`OSG.RefRank.solution`、`OSG.RefRank.profile_local`、`OSG.Normal.localized`、`OSG.Normal.implicit_stationary`、`OSG.RefRank.reference`、`OSG.RefRank.projection_rate`、`OSG.RefRank.point_second`、`OSG.RefRank.hessian_positive`、`OSG.RefRank.reference_parallel`、`OSG.RefRank.reference_visible`、`OSG.RefRank.real_rank`、`OSG.RefRank.triangulated`、`OSG.RefRank.feature_rank`、`OSG.RefRank.square`、`CutRank.camera_det`、`CutRank.cross_factors`。

### 43　Transport of path energy

**本版 8.1，第 23 页**　·　上一版 8.1，第 23 页　·　原编号 22.1

由实际换图求导及法向残差替换证明驻点与非驻点协变变换。任意二次模型的逆、解与能量变换独立证明。

入口 [OSG.Flow.chart_transport](formal/OSGFull/Covariant.lean#L66)。

关联声明　`OSG.Flow.model_transport`、`OSG.Flow.covariant_chart`、`OSG.Flow.chart_hessian`、`OSG.Flow.congruence`、`OSG.Intrinsic.chart_stress`。

### 44　Elimination commutes with moving anchors

**本版 8.2，第 23 页**　·　上一版 8.2，第 23 页　·　原编号 23.1

补入从原正定矩阵的实际分块出发构造私有消元与约化右端。移动锚点证明使用任意可逆变换及剪切。

入口 [OSG.Flow.block_view](formal/OSGFull/Arc.lean#L17)。

关联声明　`OSG.Flow.solve_shared`、`OSG.Flow.reduction`、`OSG.Flow.moving`、`OSG.Flow.eliminate`。

### 46　Optimal compression for a prescribed family

**本版 9.1，第 25 页**　·　上一版 9.1，第 25 页　·　原编号 25.1

从原正定分块和外部试探归一化推出谱界。通过有限维核证明有序谱单调性，按有效秩截断，并显式构造达到极值的左奇异方向投影。

入口 [OSG.Order.optimal_compression](formal/OSGFull/Optimal.lean#L28)。

关联声明　`OSG.Order.compress`、`OSG.Order.ordered`、`OSG.Order.extremum`、`OSG.Order.trial_schur`、`OSG.Innovation.innovation_gram`、`OSG.Innovation.rank_exchange`。

### 48　Spectral residual of a restricted response

**本版 9.2，第 26 页**　·　上一版 9.2，第 26 页　·　原编号 25.3

从组内正交基的定义与实际响应矩阵导出漏量恒等式和二至四阶矩。谱范数估计以全部向量上的等价上界表述。

入口 [OSG.Modes.response_modes](formal/OSGFull/LocalModes.lean#L30)。

关联声明　`OSG.Modes.batch`、`OSG.Modes.ritz_bound`、`OSG.Transport.missed`、`OSG.Moments.moments23`、`OSG.Observation.discarded`。

### 47　Orthogonally allocated pairs

**本版 10.1，第 27 页**　·　上一版 10.1，第 27 页　·　原编号 25.2

允许每对有不同维数。从正交配置推导压缩块正定、全体配对的对数行列式收益、最优性与等号唯一性。

入口 [OSG.Certificate.paired_optimum](formal/OSGPath/Allocation.lean#L149)。

关联声明　`OSG.Certificate.total`、`OSG.Certificate.price`。

### 49　Sharp energy recovery from a preconditioned residual

**本版 10.2，第 28 页**　·　上一版 10.2，第 28 页　·　原编号 26.1

由实际路径导出收益分数。换图证明覆盖响应、残差、步长和价差。显式对角例子同时核实两个谱端点、条件数和实际更新分数。

入口 [OSG.Flow.path_fraction](formal/OSGFull/Work.lean#L35)。

关联声明　`OSG.Flow.transported_certificate`、`OSG.Flow.sharp_example`、`OSG.Flow.path_to_gain`、`OSG.Certificate.conditioned`、`OSG.Certificate.kappa`、`OSG.Certificate.equality_case`。

### 51　Energy recovery on a local stationary graph

**本版 10.3，第 28 页**　·　上一版 10.3，第 28 页　·　原编号 27.1

从真实的观测导数、正定分块与坐标变换推出私有块、Schur 补的正定性。联合构造驻点图、速度、能量、最优步长和缺口界。

入口 [OSG.Flow.stationary_graph_and_gain](formal/OSGFull/Joined.lean#L41)。

关联声明　`OSG.Flow.positive_reduction`、`OSG.Flow.path_to_gain`。

### 50　Integrated shortfall

**本版 10.4，第 29 页**　·　上一版 10.4，第 29 页　·　原编号 26.2

从连续试探场与实际驻点图的导数到区间积分。推导残差为零时的延拓连续性、逐点余量界及积分不等式。

入口 [OSG.Flow.integrated_shortfall](formal/OSGFull/Integral.lean#L37)。

关联声明　`OSG.Flow.residual_bounds`、`OSG.Flow.corrected_cont`、`OSG.Path.primitive`、`OSG.Flow.optimize`。

### 64　Point elimination by differences

**本版 11.1，第 30 页**　·　上一版 11.1，第 30 页　·　原编号 33.1

双目投影微分、正深度下可逆性、实际相邻差分右逆及常向量核，给出点增量与差分约束之间的等价和达到最小值的见证。

入口 [OSG.Tracks.stereo_derivative](formal/OSGFull/Stereo.lean#L21)。

关联声明　`OSG.Tracks.point_elimination`、`OSG.Tracks.fiber_motion`、`OSG.Tracks.right_inverse`、`OSGTrack.sumSquare`、`OSGTrack.dualIdentity`。

### 65　Complementary energy on the edges

**本版 11.2，第 31 页**　·　上一版 11.2，第 31 页　·　原编号 33.2

允许轨迹维数随轨迹变化，从正定矩阵构造平方根，证明宽度与上下界并构造同时达到等号的试探和力。

入口 [OSG.Dual.complementary](formal/OSGFull/Dual.lean#L39)。

关联声明　`OSG.Dual.root`、`OSG.Dual.norm_formula`、`OSGTrack.dualIdentity`、`OSGTrack.gapBound`、`OSGTrack.spectralSum`。

### 70　Rank across an edge partition

**本版 11.3，第 31 页**　·　上一版 11.3，第 31 页　·　原编号 36.1

在消元前按时间给相机增量列加前缀掩码，消去公共运动后两侧支撑不相交。构造经三倍跨越轨迹数维空间的矩阵分解。

入口 [OSG.Cut.edge_rank](formal/OSGFull/Cut.lean#L67)。

关联声明　`OSG.Cut.factor`、`OSG.Cut.constant_motion`、`OSG.Tracks.regular`、`OSGGate.crossing`、`OSGShape.tripleTrack`。

### 66　Finite reprojection identity for rank-six edge stresses

**本版 12.1，第 32 页**　·　上一版 12.1，第 32 页　·　原编号 34.1

从共享点的实际相机坐标和反投影到刚体变换、平衡力、代价的迹恒等式及秩六上界。

入口 [OSG.Cloud.finite_identity](formal/OSGFull/CloudIdentity.lean#L33)。

关联声明　`OSG.Cloud.representation`、`OSG.Cloud.actual_rank`、`OSG.Cloud.scale`、`OSG.Cloud.backproject`、`OSG.Cloud.congruent`、`OSG.Cloud.incidence`、`OSG.Cloud.force`、`OSGShape.rankSix`、`OSGShape.action`、`OSGShape.centered`、`OSGStress.finiteIdentity`。

### 68　Contraction with an equilibrated force

**本版 12.2，第 33 页**　·　上一版 12.2，第 33 页　·　原编号 35.1

从真实相机、点轨迹及 Cayley 边运动求边的二阶导数，将平衡应力与观测曲率的配对还原为刚体迹公式。

入口 [OSG.Cloud.scene_curvature](formal/OSGFull/CloudScene.lean#L75)。

关联声明　`OSG.Cloud.shared_motion`、`OSG.Cloud.observed_eq`、`OSG.Cloud.lift_smooth`、`OSG.Cloud.normal_curvature`、`OSG.Cloud.edge_second`、`OSG.Cloud.depth_curvature`、`OSG.Cloud.cayley_edge`、`OSG.Cloud.along_image`、`OSGShape.polarizedDepth`、`OSGShape.contraction`、`OSGShape.polarizedMoment`。

### 55　Positive-depth basin

**本版 13.1，第 34 页**　·　上一版 13.1，第 34 页　·　原编号 29.3

归一化深度的高斯牛顿递推、严格正深度收敛的充要条件及逆深度单步结果。

入口 [Curvature.depthGN](formal/Curvature.lean#L18)。

关联声明　`Curvature.inverseGN`、`Curvature.exactBasin`。

### 53　Tangent preservation under relative retraction

**本版 13.2，第 34 页**　·　上一版 13.2，第 34 页　·　原编号 29.1

从 Cayley 公式推出正旋转和零点导数。沿任意有限边链递推姿态导数，在正深度下求锚点恢复导数。证明任意两组轨迹的路径局部性与零增量时完全消除。

入口 [OSG.Pose.rot_proper](formal/OSGFull/Cayley.lean#L38)。

关联声明　`OSG.Pose.rot_rate`、`OSG.Pose.world`、`OSG.Pose.relative`、`OSG.Pose.point_rate`、`OSG.Pose.path`、`OSG.Pose.cancellation`、`OSGProof.Scene.certifiedBA`、`OSGProof.Scene.assemble_frame`。

### 56　Two-sided test

**本版 13.3，第 35 页**　·　上一版 13.3，第 35 页　·　原编号 30.1

从范数上下界直接给出实际残差平方的严格下降与严格上升。

入口 [OSG.FiniteStep.two_sided](formal/OSGPath/Finite.lean#L8)。

### 57　Sufficient interval for strict descent

**本版 13.4，第 35 页**　·　上一版 13.4，第 35 页　·　原编号 30.2

从最小二乘定义证明投影正交性，推导允许的步长区间。

入口 [OSG.FiniteStep.projected_interval](formal/OSGFull/Descent.lean#L27)。

关联声明　`OSG.FiniteStep.fit_inner`、`OSG.FiniteStep.interval`。

### 60　Sublevel convergence

**本版 13.5，第 35 页**　·　上一版 13.5，第 35 页　·　原编号 30.5

从试探、投影最优性及原有误差条件推导子水平集不变性和几何衰减，利用紧性证明唯一极小点时的迭代收敛。

入口 [OSG.FiniteStep.sublevel](formal/OSGFull/Descent.lean#L56)。

关联声明　`OSG.FiniteStep.contraction`、`Curvature.gapRate`、`Curvature.gapLimit`、`OSGProof.Scene.run_rate`。

### 71　Projected progress and endpoint descent

**本版 14.1，第 37 页**　·　本版新增　·　原编号 14.1

证明截断进度的投影不等式，包含速度列消失的情况。非零终点协向量下得到反馈速率界与正配对。若线性求解使用另一度量，仍需检查实际方向。

入口 [OSGF.progress_optimal](formal/OSGF.lean#L58)。

关联声明　`OSGF.feedback_descent`、`OSGF.progress_normal`、`OSGF.progress_mem`。

### 72　Optimal gain along one direction

**本版 14.2，第 37 页**　·　本版新增　·　原编号 14.2

对称算子的任一正曲率方向上，证明二次收益的配方恒等式和最大值。

入口 [OSGF.direction_gain](formal/OSGF.lean#L97)。

关联声明　`OSGF.direction_optimal`。

### 73　Target energy in a conjugate subspace

**本版 14.3，第 37 页**　·　本版新增　·　原编号 14.3

对有限共轭族给出子空间最优解、残差正交、收益累加与二次型差距。共轭性是前提，未将浮点迭代或 PCG 递推作为已形式化结论。

入口 [OSGF.galerkin_optimal](formal/OSGF.lean#L189)。

关联声明　`OSGF.galerkin_gain`、`OSGF.galerkin_gap`、`OSGF.galerkin_residual`、`OSGF.expansion_mem`。

### 63　Monotone descent on visible scenes

**本版 14.4，第 39 页**　·　上一版 14.1，第 38 页　·　原编号 32.2

对实际有限次迭代证明正旋转、正深度、接受后的损失一致及单调性。无解的提案被跳过，在正则非驻点处步长预算充分时有严格下降。

入口 [OSG.Guard.iterated](formal/OSGFull/Guard.lean#L74)。

关联声明　`OSG.Guard.safe`、`OSG.Guard.strict`、`OSG.Guard.regular`、`OSG.Guard.proper_scene`、`OSG.Guard.proper_axes`、`OSG.Guard.cay_eq`、`OSGProof.Scene.certifiedBA`、`OSGProof.Scene.certifiedRun`、`OSGProof.Scene.advance_strict`。

### 4　Localization

**本版 A.1，第 44 页**　·　上一版 A.1，第 43 页　·　原编号 2.4

在实际位姿坐标函数生成的实代数上，证明共同坐标下的深度、像素、倒数方程的商环与乘积局部化同构。固定所有旋转并沿直线改变相机中心和点，证明严格正深度稠密性与消元理想等价。在任意实交换代数上验证旋转四元数图册覆盖，从原始树链接的十一组标量残差构造商环，沿两类树传播并验证双方生成元映射互逆。

入口 [OSG.DepthTree.localization](formal/OSGFull/DepthTreeIso.lean#L46)。

关联声明　`OSG.DepthTree.elimination`、`OSG.DepthTree.local_iso`、`OSG.DepthTree.ideal_iff`、`OSG.DepthTree.quotient_lift`、`OSG.DepthTree.quotient_unique`、`OSG.DepthTree.Valid.assemble_extract`、`OSG.DepthTree.Consistent.extract_assemble`、`OSG.DepthTree.Valid.extract_ok`、`OSG.DepthTree.Consistent.valid`、`OSG.DepthTree.propagate`、`OSG.DepthTree.unique_link`、`OSG.DepthTree.universal_lift`、`OSG.DepthTree.universal_unique`、`OSG.DepthRing.localization`、`OSG.DepthRing.extension`、`OSG.DepthRing.extension_unique`、`OSG.DepthRing.elimination`、`OSG.DepthRing.dense`、`OSG.DepthRing.dense_lift`、`OSG.DepthRing.positive_density`、`OSG.DepthRing.iso`、`OSG.DepthRing.ideal_test`、`OSG.DepthRing.pixel`、`OSG.DepthRing.clear`、`OSG.DepthRing.start_move`、`OSG.DepthRing.along_move`。

### 8　Positive eigenvector test

**本版 A.2，第 44 页**　·　上一版 A.2，第 43 页　·　原编号 4.1

对任意非空有限相机和点集，从真实平面相机中心、正深度三维点和任意观测出发。证明中心化与归一化前后保留像素与最优性，推导最高特征空间内存在严格正向量的充要条件。

入口 [OSG.Parallel.world_positive](formal/OSGFull/ParallelWorld.lean#L105)。

关联声明　`OSG.Parallel.world_spectral`、`OSG.Parallel.world_iff`、`OSG.Parallel.normalize`、`OSG.Parallel.lift`、`OSG.Parallel.centered_iff`、`OSG.Parallel.cost_split`、`OSG.Parallel.spectral`、`ObsGeom.track_exists_spectral`。

### 10　Cyclic consistency of six-ray observations

**本版 A.3，第 44 页**　·　上一版 A.3，第 43 页　·　原编号 5.1

从六根光线和正深度构造可行解，证明闭环等价于零代价。由有界收敛子列和旋转限制证明不闭合时的严格正间隙。

入口 [OSG.Ring.ring_iff](formal/OSGFull/RingGap.lean#L42)。

关联声明　`OSG.Ring.strict_gap`、`OSG.Ring.exact_fit`、`OSG.Ring.relax`、`OSG.Ring.unique`、`OSG.Ring.force_roll`、`OSG.Ring.limit`、`OSG.Ring.close`、`ObsGeom.six_rays`、`ObsGeom.six_matches`、`ObsGeom.ring_necessary`。

### 11　Dual characterization of box infeasibility

**本版 A.4，第 45 页**　·　上一版 A.4，第 44 页　·　原编号 5.2

按有限维展开和逐变量消去证明线性不等式的备择定理，由各边的五条线性约束推出平衡世界力、严格分离和支撑下界。

入口 [OSG.Poly.certificate](formal/OSGFull/Boxes.lean#L76)。

关联声明　`OSG.Poly.alternative`、`OSG.Poly.separate`、`OSG.Poly.recover`、`OSG.Poly.support`、`OSG.Poly.support_lower`、`ObsGeom.balanced_blocks`、`ObsGeom.dual_excludes`。

### 18　Dimension of the one-dimensional family

**本版 B.1，第 46 页**　·　上一版 B.1，第 45 页　·　原编号 8.2

对物理立体代价证明连续编码与维数充足时的零误差。由模二余边界、交错标号和旗细分自证 Tucker 引理及 Borsuk–Ulam，闭合原常数的上下界以及统一维数的 Θ 渐近阶。

入口 [OSG.Antipode.capacity](formal/OSGFull/AntipodeOrder.lean#L23)。

关联声明　`OSG.Antipode.width_bounds`、`OSG.Antipode.uniform_rate`、`OSG.Antipode.dimension_order`、`OSG.Antipode.tucker`、`OSG.Antipode.borsuk_ulam`、`OSG.Antipode.no_odd_map`、`OSG.Antipode.fan_rule`、`OSG.Antipode.sub_δ`、`OSG.Antipode.fund_δ`、`OSG.Width.physical_upper`、`OSG.Width.upper_bound`、`OSG.Width.exact_width`、`OSG.Width.dim_upper`、`OSG.Width.odd_if_better`、`OSG.Width.width_obstruction`、`OSG.Width.rate_alternative`、`ObsGeom.bw_collision`、`ObsGeom.bw_moments`。

### 19　Elimination of four pixel corrections

**本版 B.2，第 48 页**　·　上一版 B.2，第 47 页　·　原编号 9.1

由任意两根非平行单位轴和实际光线约束构造最优像面修正，证明最小代价和正深度参数化的双向等价。

入口 [OSG.Rays.optimal](formal/OSGFull/Rays.lean#L39)。

关联声明　`OSG.Rays.depth_profile`、`ObsGeom.ro_minimum`、`ObsGeom.ro_cross_transport`。

### 20　Harmonic basis for branch numerators

**本版 B.3，第 48 页**　·　上一版 B.3，第 47 页　·　原编号 9.2

由真正的两光线最小值、SO(3) 与单位球约束分解成对称无迹及反对称部分。用非正交实基给出 315 项展开，系数在选取位姿之前量化。

入口 [OSG.Harmonics.branch_expansion](formal/OSGFull/BranchNumerator.lean#L88)。

关联声明　`OSG.Harmonics.tensor_square`、`OSG.Harmonics.harmonic_mem`。

### 21　Coefficient rules

**本版 B.4，第 49 页**　·　上一版 B.4，第 48 页　·　原编号 10.1

以严格下水平集表示下确界，证明线性泛函的闭半空间包含闭凸包。结合真实张量收缩和独立加法，允许空分支和未取到的下确界。

入口 [OSG.Profiles.closed_hull](formal/OSGFull/Hull.lean#L8)。

关联声明　`OSG.Profiles.eliminated_hull`、`ObsGeom.sa_merge`、`ObsGeom.sa_hidden`、`ObsGeom.sa_convex`。

### 22　Rational merge

**本版 B.5，第 49 页**　·　上一版 B.5，第 48 页　·　原编号 10.2

由基函数乘积展开推出双线性系数规则，显式构造补零嵌入。证明可行性等价、分式代价相加和阈值查询合并。隐藏变量时，分子、分母及各个正性条件在同一状态收缩。

入口 [OSG.Coefficients.merge](formal/OSGFull/RationalMerge.lean#L23)。

关联声明　`OSG.Coefficients.padding`、`ObsGeom.sf_plus_on`、`ObsGeom.sf_plus_cost`、`ObsGeom.sf_merge`、`ObsGeom.sf_hidden`、`ObsGeom.sa_product`、`ObsGeom.sf_slice_on`、`ObsGeom.sf_slice_cost`。

### 23　Two charts in each camera order

**本版 B.6，第 50 页**　·　上一版 B.6，第 49 页　·　原编号 11.1

对原始两光线代价证明两种次序、极限边、无穷远截断和小参数区间的覆盖与取最小。

入口 [OSG.Oblique.minimum](formal/OSGFull/ObliqueMinimum.lean#L69)。

关联声明　`OSG.Oblique.cover`、`OSG.Oblique.faces`、`OSG.Oblique.flip_order`、`OSG.Oblique.infinity_bound`、`OSG.Oblique.small_parameter`、`ObsGeom.rc_chart`、`ObsGeom.rc_inverse`、`ObsGeom.rc_endpoint`。

### 24　Endpoint bound

**本版 B.7，第 51 页**　·　上一版 B.7，第 50 页　·　原编号 11.2

不要求下确界可达。由可夹住每个点的网格及逐参数二次上界推出取下确界后的误差界。

入口 [OSG.FiniteStep.endpoint](formal/OSGPath/Finite.lean#L46)。

### 25　Uniform ratio grid

**本版 B.8，第 51 页**　·　上一版 B.8，第 50 页　·　原编号 11.3

直接构造候选网格。由两个参数区间的曲率和边界裁剪估计推导误差和操作数界。

入口 [OSG.Oblique.grid_solve](formal/OSGFull/ObliqueCount.lean#L34)。

关联声明　`OSG.Oblique.tracks`、`OSG.Oblique.uniform_grid`、`OSG.Oblique.operations`、`OSG.Oblique.main_quad`、`OSG.Oblique.small_quad`、`OSG.Oblique.clip`、`OSG.Oblique.main_curve`、`OSG.Oblique.small_curve`、`OSG.Oblique.mesh`、`ObsGeom.sc_majorant`、`OSG.FiniteStep.endpoint`。

### 26　Selection on five pose coordinates

**本版 B.9，第 52 页**　·　上一版 B.9，第 51 页　·　原编号 11.4

对所有物理输入证明两种次序和矩形下的双目均值、公共分母、跨图选择、误差及数量上界。由四元数覆盖和直接代数展开证明每区共用 1024 项，满足原 8085 项的数量界。采用论文允许的显式张成列表，未形式化球谐分解本身。

入口 [OSG.Quat.selection](formal/OSGFull/QuatSelection.lean#L10)。

关联声明　`OSG.Quat.coefficients`、`OSG.Quat.feature_count`、`OSG.Quat.encode`、`OSG.Quat.joint_exact`、`OSG.Quat.aggregate`、`OSG.Quat.represented`、`OSG.Quat.forward`、`OSG.Quat.smooth_eval`、`OSG.Quat.ambient_compact`、`OSG.Quat.cover`、`OSG.Quat.onto`、`OSG.Quat.range`、`OSG.Packing.joint_selection`、`OSG.Packing.family`、`OSG.Packing.positive_denominator`、`OSG.Packing.main_numerator`、`OSG.Packing.near_numerator`、`ObsGeom.sp_keep`、`ObsGeom.sp_box`、`ObsGeom.sp_ratio`。

### 27　Conditional minimum at prescribed depths

**本版 C.1，第 53 页**　·　上一版 C.1，第 52 页　·　原编号 12.1

由物理相机和正深度构造实际行选择与逐行增广子式判据，推导固定切片的唯一最优点和精确加权代价。按秩证明旋转的 35 项展开、中心二次及四相机支撑。显式标量决策树计算点、可行性和代价，k≥3 时运算数至多 14000k。

入口 [OSG.Aug.slicing](formal/OSGFull/AugRows.lean#L50)。

关联声明　`OSG.Aug.physical_test`、`OSG.Aug.equivalent`、`OSG.Aug.single`、`OSG.Aug.drop_iff`、`OSG.Aug.support`、`OSG.Aug.actual_minor`、`OSG.Aug.along_centers`、`OSG.Aug.along_axis`、`OSG.CostMany.fixed_depth`、`OSG.CostMany.correct`、`OSG.CostMany.arithmetic`、`OSG.OrderMany.basis_order`、`OSG.OrderMany.uniform`、`OSG.OrderMany.order_three`、`OSG.OrderMany.feature_count`、`OSG.OrderMany.A2.representation`、`OSG.Many.conditional`、`OSG.Many.choose_rows`、`OSG.Many.sizes`、`OSG.Many.rank_test`、`OSG.Many.recover`、`OSG.Many.pinhole`、`OSG.Many.variance`、`OSG.Many.value`、`OSG.Many.rank_one`、`OSG.Many.two_normal`、`OSG.Many.two_tangent`、`OSG.Many.rank_three`、`OSG.Many.three_normal`、`OSG.Many.cofactor`、`OSG.Many.pivot_cross`、`OSG.Many.pivot_triple`、`OSG.Many.self_discrepancy`、`OSG.Many.joint_center_degree`、`OSG.Many.normal_support`、`OSG.Many.tangent_support`、`OSG.Many.single_test`、`OSG.Many.scan_spec`、`OSG.Many.scan_basis`、`OSG.Many.scan_width`、`OSG.Many.pivot_contraction`、`ObsGeom.affine_step`、`ObsGeom.det_affine_min`。

### 28　Regular three-view obstruction

**本版 C.2，第 54 页**　·　上一版 C.2，第 53 页　·　原编号 13.1

从相机数、轨迹数及正截顶值生成真实正深度像素。完成平方、紧性与隐函数定理给出唯一极小、统一深度界和零点导数；以复根分离得到可逆响应，局部逆限制于正参数盒给出开片。连续编码界用已证的 Borsuk–Ulam；任意编码与有限半代数解码模板的界用代数独立性直接证明。

入口 [OSG.Responses.three_view](formal/OSGFull/ResponseComplete.lean#L9)。

关联声明　`OSG.LiftBound.joint_decoder`、`OSG.Responses.family`、`OSG.Responses.optimal`、`OSG.Responses.mean`、`OSG.Responses.realized`、`OSG.Responses.full_patch`、`OSG.Responses.open_patch`、`OSG.Responses.differentiable`、`OSG.Responses.sample`、`OSG.Responses.no_relation`、`OSG.Responses.independent`、`OSG.Responses.root`、`OSG.Responses.isolated`、`OSG.Axial.baseline`、`OSG.Axial.track`、`OSG.Axial.winner_minimum`、`OSG.Axial.total_square`、`OSG.Axial.coordinates`、`OSG.Axial.noiseless`、`OSG.Axial.pinhole`、`OSG.Axial.uniform_optimum`、`OSG.Axial.value_deriv`、`OSG.Axial.depth_bounds`、`OSG.Axial.transverse`、`OSG.Axial.centers_injective`、`OSG.DimBound.continuous_encoder`、`OSG.DimBound.semialgebraic_decoder`、`OSG.DimBound.test_decoder`、`OSG.DimBound.finite_templates`、`OSG.DimBound.Semi.isolated`、`OSG.DimBound.rank_bound`、`OSG.DimBound.independent_patch`、`OSG.Antipode.borsuk_ulam`。

### 29　No fixed size semidefinite lift

**本版 C.3，第 55 页**　·　上一版 C.3，第 54 页　·　原编号 13.2

从非空仿射切片和投影构造有限参数，证明闭包不改变下支持并得到四次方增长换算。通过多项式根的连续提升与消元，证明带量词实公式的唯一输出为代数元，应用于半正定约束及未必取到的下确界，再接入第28条的物理族。

入口 [OSG.LiftBound.physical](formal/OSGFull/LiftBoundPhysical.lean#L14)。

关联声明　`OSG.LiftBound.physical_growth`、`OSG.LiftBound.joint_decoder`、`OSG.LiftBound.response_bound`、`OSG.LiftBound.support_algebraic`、`OSG.LiftBound.tame_support`、`OSG.LiftBound.tame_psd`、`OSG.LiftBound.isolated`、`OSG.LiftBound.tame_vector`、`OSG.LiftBound.project`、`OSG.LiftBound.lift_scalar`、`OSG.LiftBound.encode_support`、`OSG.LiftBound.support_iff`、`OSG.LiftBound.support_closure`、`OSG.LiftBound.represent`、`OSG.LiftBound.encode`、`OSG.LiftBound.slice`、`OSG.LiftBound.entry_card`、`OSG.LiftBound.triangle_card`、`OSG.LiftBound.quartic`、`OSG.DimBound.finite_templates`、`OSG.Responses.three_view`。

### 31　Exact rank on a smooth box

**本版 C.4，第 56 页**　·　上一版 C.4，第 55 页　·　原编号 14.2

在任意有限个可分离候选中逐点取值。利用有限选择的重复、方向导数和连通性直接证明分离，无需借用混合秩下界。

入口 [OSG.Separation.rank_one](formal/OSGFull/Separation.lean#L80)。

关联声明　`OSG.Separation.collision`、`OSG.Separation.uniform`、`CutRank.rank_zero_split`。

### 35　Normalized winning graph

**本版 D.1，第 56 页**　·　上一版 D.1，第 55 页　·　原编号 16.1

减去各自最小值后，从径向测试族及最小值可达性证明全体并列最优选择与获胜图相等的双向等价。

入口 [OSG.Winning.equivalence](formal/OSGPath/Winning.lean#L76)。

### 36　Generic dimension of the quotient

**本版 D.2，第 57 页**　·　上一版 D.2，第 56 页　·　原编号 16.2

相机组定义位移行；零化子恰为各连通分量上的常量。剔除孤立顶点后得到每个块的维数。以有限集合自映射的非空纤维列举划分。由秩稳定、微扰和直和分解证明通用超平面公式，并通过双对偶评价映射拉回相机中心。对任一合法主元计算比值的真实微分，包括空族。

入口 [OSG.Masks.quotient_dimension](formal/OSGFull/ObserverRatio.lean#L39)。

关联声明　`OSG.Masks.translation`、`OSG.Masks.ratio_row`、`OSG.Masks.same_span`、`OSG.Masks.stacked`、`OSG.Masks.pivot_span`、`OSG.Masks.graph_price`、`OSG.Masks.incident_rank`、`OSG.Masks.kernel`、`OSG.Hyperplane.generic`、`OSG.Hyperplane.least_of_stable`、`OSG.Hyperplane.generic_both`、`OSG.Hyperplane.perturb`、`OSG.Hyperplane.weighted`、`OSG.Hyperplane.good_group`、`OSG.Hyperplane.direct`、`OSG.Hyperplane.tight`、`OSG.Hyperplane.upper`、`Observable.merge_dimension`、`Observable.data_rank`。

### 37　Finite polynomial certificates on a regular chain

**本版 D.3，第 58 页**　·　上一版 D.3，第 57 页　·　原编号 17.1

对维数可变的接口与私有变量，直接由紧致定义域、阶段连续、局部二阶光滑、唯一内点极小及总 Hessian 正定构造真正的多元多项式证书。推导扰动余量、前缀二阶光滑性、递推、加权逼近与两重下确界等式，包含空链。

入口 [OSG.ChainPolyVar.finite_polynomial_certificate](formal/OSGFull/ChainPolyVarCertificate.lean#L39)。

关联声明　`OSG.ChainPolyVar.regular_chain`、`OSG.ChainPolyVar.margin`、`OSG.ChainPolyVar.pref_smooth`、`OSG.ChainPolyVar.coupled_min`、`OSG.ChainPolyVar.bellman`、`OSG.ChainPolyVar.unique_prefix`、`OSG.ChainPolyVar.certificate`、`OSG.ChainPolyVar.exact_dual`、`OSG.ChainPoly.smooth_value`、`OSG.ChainPoly.growth`、`OSG.ChainPoly.globalization`、`OSG.ChainPoly.branch`、`OSG.ChainPoly.envelope`、`OSG.ChainPoly.weighted`、`OSG.ChainPoly.finite_polynomial_certificate`、`ChainCert.cleared_stationary`、`ChainCert.pivot_exact`、`ChainCert.chain_step`。

### 38　Denominator truncation

**本版 D.4，第 59 页**　·　上一版 D.4，第 58 页　·　原编号 18.1

分子允许任意非负标量和光滑函数，涵盖带权平方范数。直接证明两个双边估计以及基点处值和一、二阶 Fréchet 导数相同。

入口 [OSG.Jet.truncation](formal/OSGFull/Truncation.lean#L63)。

关联声明　`OSG.Jet.estimate`、`OSG.Jet.cubic`、`Moments.lowerCubic`、`Moments.positiveQuartic`、`Moments.summedPacket`。

### 42　Covariant defect

**本版 E.1，第 59 页**　·　上一版 E.1，第 58 页　·　原编号 21.2

由二阶微分构造无挠且度量相容的联络。在闭区间上以指数权重构造压缩映射，证明线性微分方程存在解并构造终端单位标架。对满足平行输运方程的任意标架逐坐标推导积分公式。

入口 [OSG.Transport.defect](formal/OSGFull/TransportFrame.lean#L71)。

关联声明　`OSG.Transport.frame`、`OSG.Transport.linear_ode`、`OSG.Transport.contracting`、`OSG.Transport.integral_bound`、`OSG.Flow.torsion_free`、`OSG.Flow.metric_compatibility`、`OSG.Flow.fundamental_form`、`OSG.Flow.covariant_rate`、`OSG.Flow.covariant_defect`、`OSG.Intrinsic.covariant`、`OSG.Intrinsic.stress`、`OSG.Path.feedback`。

### 45　Closure of the mixed form

**本版 E.2，第 60 页**　·　上一版 E.2，第 59 页　·　原编号 23.2

对复合映射直接求两阶导数，由私有块正定导出正交消项。按任意有限次线性装配归纳证明联合与分层消元的提升和两种形式一致。

入口 [OSG.Assembly.second_chain](formal/OSGFull/Mixed.lean#L9)。

关联声明　`OSG.Assembly.horizontal`、`OSG.Assembly.closure`、`OSG.Assembly.composition`、`OSG.Assembly.fold`、`OSG.Assembly.independence`、`OSG.Observation.cubic_drop`、`OSG.Observation.lift_compose`、`OSG.Observation.sym_pull`。

### 58　Local radius recursion

**本版 F.1，第 61 页**　·　上一版 F.1，第 60 页　·　原编号 30.3

从任意斜对称生成元构造有限维 Cayley 变换。对任意满足原不变量的曲线证明三种操作保持余项界，包含零步长。

入口 [OSG.Radius.init](formal/OSGFull/Radius.lean#L30)。

关联声明　`OSG.Radius.shift`、`OSG.Radius.rigid`、`OSG.Radius.rotate`、`Curvature.cayleyJet`、`Curvature.addRadius`、`Curvature.pathBound`。

### 59　Defect bounds for a fixed track family

**本版 F.2，第 62 页**　·　上一版 F.2，第 61 页　·　原编号 30.4

从 Cayley 路线及双目投影的光滑性，在紧邻域用二阶导数界证明有限图的统一估计和非零极限方向的严格下降。

入口 [OSG.Uniform.compact_trial](formal/OSGFull/Uniform.lean#L12)。

关联声明　`OSG.Uniform.compare`、`OSG.Patch.walk_smooth`、`OSG.Patch.smooth_at`、`OSG.Patch.finite_patch`、`OSG.Patch.strict`、`Curvature.channelBounds`、`Curvature.worldCenter`。

### 61　Conditional local order

**本版 F.3，第 62 页**　·　上一版 F.3，第 61 页　·　原编号 31.1

对实际目标函数按 Fréchet 导数构造梯度、Hessian 和迭代。由相对算子界与线段上的中值定理推导 H 球不变性和二三次更新误差界。

入口 [OSG.Chord.order](formal/OSGFull/Chord.lean#L97)。

关联声明　`OSG.Chord.contraction`、`OSG.Chord.comparison`、`OSGProof.Model.chord_order`、`Curvature.cubicBound`、`Curvature.quarticBound`。

### 62　Axis recovery

**本版 F.4，第 62 页**　·　上一版 F.4，第 61 页　·　原编号 32.1

由任意欧氏距离保持映射恢复正交矩阵与唯一中心，不要求另给逆映射。

入口 [OSG.Axes.recover](formal/OSGPath/Axes.lean#L9)。

### 67　Sufficient window test

**本版 F.5，第 63 页**　·　上一版 F.5，第 62 页　·　原编号 34.2

用新旧相机与共享点定义实际代价和约束。证明前缀及平均算子界、窗口半正定检验、按观测散射、权重分配和还原到原轨迹后的收益上下界。

入口 [OSG.Window.window_certificate](formal/OSGFull/WindowScatter.lean#L49)。

关联声明　`OSG.Window.physical`、`OSG.Window.scatter`、`OSG.Window.shares`、`OSG.Window.propagated`、`OSG.Window.error`、`OSG.Window.prefix_bound`、`OSG.Window.average`、`OSG.Window.moment_error`、`OSG.Window.incidences`、`OSG.Window.incidence_bound`、`OSG.Window.compatible_scene`、`OSG.Window.gain`、`OSGWindows.margin`、`OSGWindows.localSum`、`OSGWindows.finalGap`。

### 69　Asymptotic correction at small residuals

**本版 F.6，第 63 页**　·　上一版 F.6，第 62 页　·　原编号 35.2

在固定的三阶光滑观测映射下，用伴随定义曲率作用。由原始两次正规方程和有界左逆，推导校正二阶、实际新梯度三阶的大 O 界。

入口 [OSG.Small.small_stress](formal/OSGFull/Correction.lean#L29)。

关联声明　`OSG.Small.curvature`、`OSG.Small.taylor_pair`、`OSG.Small.rate.shift`、`OSGShape.correctionGain`、`OSGShape.localError`、`OSGShape.gradientError`。
