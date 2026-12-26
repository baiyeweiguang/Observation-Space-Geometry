# 编译后的声明复核

在根目录执行 `sh checks/check.sh` 可再次检查编译结果。该脚本读取 `OSG_LEAN_WORK` 指定目录下的项目编译模块，以及 `MATHLIB_LEAN_PATH` 指定的 mathlib 和依赖。若需先构建这些模块，可将两个变量设为绝对路径并导出，再执行 `sh formal/check.sh`。模块的 Lean 版本为 4.26.0。

`DependencyGraph.lean` 在 Lean 环境中从 4,121 个已索引声明出发，读取其类型与证明的常量依赖，其中 11 项来自 OSGF。`compare.py` 在依赖图上反向传播公理集合，与 `docs/theorems.tsv` 逐项比对。临时图在进程结束后移除。

`CombinedCheck.lean` 导入已编译库，引用所有被索引的声明，并以单次公理查询复核依赖并集。新增的 batch181 将 batch180 所覆盖的旧模块与 OSGF 的 11 项定理合并。这两项检查可发现依赖与存档不一致的情况。它们假定被加载的模块与源文件匹配。需要从源码独立验证时使用 `formal/check.sh`。
