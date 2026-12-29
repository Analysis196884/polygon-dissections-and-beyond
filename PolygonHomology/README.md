# 正多边形等分的交换同调 · Lean 4 核验说明

本项目对应《正多边形等分问题研究笔记》主要结果 Ⅱ，重点是 §4.1–4.2，并覆盖后续转移、逼近和十二边形分类中可以独立核验的步骤。续篇指《正十二边形十六等分的有限交换分类》。

**最值得先看的结果是 `Polygon.Regions.RingOfSets.main`。** 给定双层摆放、基本域和一个简单奇圈，Lean 在下述区域模型中证明了

$$
 Q\sim_F Q' \ \Longrightarrow\ Q\sim_{\rm form}Q'
 \quad\Longleftrightarrow\quad
 \Delta(Q,Q')=0\in H_1(\Gamma,M).
$$

借入并归还相同材料也等价于右边的条件。这里没有假设整数核已由集合交换生成。这个图论步骤本身有证明。**从零差类推出普通有限交换，尚须另外验证几何修补。**

**核验结果**　25 个源码模块共 3,430 行，另有入口、审计和声明打印文件。全量重编译通过，950 个安全声明（含自动生成项）的传递依赖只含 Lean 的三个标准公理。主入口位于命名空间 `Polygon.Regions.RingOfSets` 和 `Polygon.Motion.Model` 下。

## 1. 先看哪些文件

| 想核对的问题 | 源文件或包内记录 | 主要入口，省略前缀 `Polygon.` |
|---|---|---|
| 最终定理究竟假设了什么 | `Statements.txt`，由 `Statements.lean` 生成 | 搜索 `RingOfSets.main` 和 `GeometricInput` |
| 运动图的商为何是群同调 | `Bar.lean`、`Motion.lean`、`Comparison.lean` | `Motion.Cut.comparison` |
| 原稿 4.2.2 的整数部分 | `Integer.lean`、`Moves.lean` | `Motion.Integer.OddWitness.integral_iff`、`Motion.balanced_iff` |
| 为何可以要求每个运动最多出现一次 | `Circuit.lean`、`Elimination.lean`、`OddGraph.lean` | `Motion.Graph.HasOdd.generation` |
| 借料、同步交换、完整的零类判据 | `Stable.lean`、`Criterion.lean`、`Dissection.lean` | `Motion.Stock.stable_table`、`Motion.Model.theorem_4_2_2`、`Regions.Pieces.main` |
| 从区域构造系数与基本域切分 | `Regions.lean`、`Algebra.lean` | `Regions.RingOfSets.comparison`、`Regions.RingOfSets.main` |
| 哪些命题依赖几何修补 | `Exchange.lean`、`Local.lean` | `Motion.Model.criterion`、`Motion.Model.classify` |
| 内核检查与公理依赖 | `verify.sh`、`Audit.lean`、`verification.log` | 整体检查及 53 个重点声明的 `#print axioms` |

## 2. 模型和证明边界

在作用集 $X$ 上给定一个区域环 $\mathcal R$，包含空集，对有限并、差和运动封闭。允许所有区域都有界。取有限子群 $H$，运动 $T$，要求 $\Gamma=\langle H,T\rangle$。切分所需的两个条件是

* 存在 $W\subseteq X$，每个 $p\in X$ 恰有一个 $h\in H$ 满足 $h^{-1}p\in W$。
* 每个 $U\in\mathcal R$ 都满足 $U\cap W\in\mathcal R$。不要求 $W$ 有界。

`RingOfSets.Simple` 是有限值、支撑包含于某个允许区域、在任意允许区域上各水平集仍为允许区域的函数。Lean 从上面的区域环构造 $\mathbb Z$ 和 $\mathbb F_2$ 两种系数，证明模 2 映射满射、核为两倍整数函数、整数模无 2 扭结，以及示性函数张成整数模。`Regions.Family.cycle_iff` 把余不变模上的循环条件写成轨道和相等。

给定参考原型 $b$，真解定义为与 $b$ 有相同整数覆盖函数的二值图案。若 $b$ 恰好覆盖母图 $P$，这就是固定该母图的覆盖方程。`Pieces.model` 要求每步的背景和所有待交换副本在每点的总占用至多为一。`Balanced` 逐个群元素比较 $FA,FB$ 的出现次数。借料模型允许非负整数重数，每一步只取已有材料。若额外要求借料时同一步内各副本也不能重叠，还需几何细分引理。

**与平面多边形的衔接。** 本项目使用逐点相等。原稿忽略边界，在具体实例中要给出能处理边界及非自由轨道的点模型，或把这些结论搬到相应的零测集商上。比如镜轴上的固定点会破坏上述代表唯一性，不能直接把整个平面和闭扇区代入。这项衔接、特定多边形的摆放坐标和覆盖证书均未在本项目中核验。

## 3. 第四章的关键证明

### 定理 4.1.4

取运动图的边集 $\Gamma$ 与顶点集 $H\backslash\Gamma$，边 $g$ 的端点是 $Hg,HTg$。设 $d(g)=[HTg]-[Hg]$，在特征 2 下减号即加号。定义

$$
 Z=\ker\bigl(M\xrightarrow{T-1} M\longrightarrow M_H\bigr),\qquad
 B=\operatorname{span}\Bigl\{\sum_g c_g\,g x:\ d c=0,\ x\in M\Bigr\}.
$$

所有链均为有限支撑。右侧同调按非齐次 bar 复形的次数 0、1、2 定义。微分取
$d_1[g,x]=gx-x$ 及 $d_2[f,g,x]=[fg,x]-[g,x]-[f,gx]$。`Bar.complex` 证明 $d_1d_2=0$，`Bar.H₁` 是实际的 $\ker d_1/\operatorname{im}d_2$。

证明直接构造两个方向的映射。令 $C$ 是基本域限制，$P(x)=\sum_{h\in H}[h,C(h^{-1}x)]$，定义
$$
 J(g,x)=[g,x]-P(gx)+P(x).
$$
$J$ 在 $H$ 上为零。沿运动图任意有限链求和后内部顶点消去。反向映射为每个 $g$ 选取从 $H$ 到 $Hg$ 的链，并把每条边作用在系数上后求和。两种选择相差一个循环，故在 $M/B$ 中相等。关键恒等式是

$$
 \ker J(T,-)=B,\qquad
 \mathrm{forward}(\mathrm{backward}(q))=q-P(\partial q).
$$

在闭链上修正项消失，得到 $Z/B\simeq H_1(\Gamma,M)$。`Motion.comparison_natural` 验证系数变换的相容性，也允许两边选不同的切分。此路线直接使用 bar 定义，未另证一般的 Tor 比较定理或 Shapiro 引理。

### 命题 4.2.1 和定理 4.2.2

1. **借料。** 在非负材料的加法子幺半群上，允许共同背景和可逆规则。Lean 证明可达差构成加法子群，再把关系平移到给定起点。`Stock.formal_eq` 证明只使用允许的基图案足以生成整个形式关系模。
2. **整数提升。** 整数关联 $d_+$ 在两端都取正号。奇圈交替赋号给出 $d_+o=2[H]$。右移这条链能补掉任意顶点的两倍。先提升模 2 关系，再用覆盖相等与无 2 扭结消去修正项。这一步允许重复边。
3. **消去重复边。** 简单奇圈用从每个顶点出发的偶长简单路加一条未用的闭合边编码。圈上各点都有系数全为 $\pm1$ 的两倍提升。任取两份提升，作半和、半差，得到两个顶点之和与差的 $0,\pm1$ 提升。沿一个与旧图相交的奇圈逐边扩张。遇到新顶点时，关系在新边上的系数被迫为零。回到旧顶点时，用已构造的提升闭合新边，减去这条关系的适当倍数。最后用右乘的边传递性和群生成条件吸收任意有限支撑。
4. **回到原型。** 把各边系数的正负部分拆成不交集合，逐运动恢复多重集等式。由此推出形式交换判据。普通交换的不变性和三解差类的加法公式都不需要奇圈。

## 4. 后续结果的核验范围

| 原稿或续篇 | Lean 已证 | 在具体问题中还要证明 |
|---|---|---|
| §5.4 转移 | `Transfer.trH₁` 用有限右陪集和 Schreier 因子构造转移。`push_tr_closed` 证明推出后为指数倍，`natural` 证明与系数变换相容 | 将指定运动群、平移群和多边形系数实例化 |
| 五边形、十二边形转移核 | `Mirror.whenOdd`、`whenEven` 计算二面体特征空间。`Detection.Cover.kernelIso` 从正合的群扩张和交换比较图推出核同构。`five` 和 `twelve` 的值域分别为 $\mathbb F_2$ 和 $\mathbb F_2^2$ | 建立相应的四维提升、相对同调与对偶比较，构造 `Detection.Cover`。两例的实际核维数以及四个真实分割尚未全部核验 |
| 奇数 $n\ge7$ 与第六章 | `Detection.line_family` 从互异的右边界轨道标记、共同的左标记及转移消失，构造有限支撑自由空间到核的线性单射。`Band.strip_iff`、`quadratic_cancel` 证明条带宽度判据的代数部分和八点二次消去 | 构造实际的线轨道读数、平面关系、独立步长和实数指标族，证明维数上界及母图内的实现 |
| 续篇第 3–6 页局部图 | `Block.finite_check` 对 9 点和 12 点编码检查 $2^9+2^{12}=4608$ 个子集。`BlockFacts.lean` 导出独立集、割重和直径上界。`Growth.impossible` 在给定计数不等式下证明半径 49153 对应的增长矛盾 | 证明全部几何块均有这些编码，建立全图计数、有限匹配判据和局部降度。不能由枚举直接推出修补存在 |
| 续篇第 7–9 页分类和问题 5.3.3 | `Regions.readers` 从分离条件得到线性读数。`Motion.Model.chart_step` 从整数覆盖和占用条件推出运动多重集相等。`classify` 在给出 `GeometricInput` 后证明真解的有限交换类与整个 $H_1$ 双射。`Band.two_endpoints` 逐端点消去自反标记，`cross_self_orbits` 给出条件性推论 | 构造保持真解、改变量在 $B$ 内的修补映射，给出每个基本翻转的有限细分证书，以及高度和镜轴检测公式。问题 5.3.3 尚无端到端的几何形式化 |
| §5.3、§7.1 面积闭包 | `Motion.Problem.small_reps`、`nonattainment`、`reduced_zero`、`density_of_closure` 证明小代表、非零差类距离为正及两个方向的闭包结论 | 在面积度量中验证非空性、修补、平移不变性与所需连续性，再证明稠密性或 $\overline B=Z$ 之一。原稿窄带子族的稠密性不能直接用于全体真解 |
| §7.4–7.5 可测系数 | `Motion.change_zero` 和 `summable_obstruction` 证明系数变换与有限种运动表下的可求和必要条件。`Mirror.no_symmetric_filling` 从共同平移不变元被反射固定等条件推出对称填充障碍 | 归一化到有限种运动表、可测函数空间和有界支撑完备性、遍历性、具体镜轴类的识别，以及构造收敛交换序列的逆向论证 |

这里的 `GeometricInput` 有实质内容。它要求整个模 2 覆盖纤维上的修补，而且每次基本翻转都能细分成有限个满足占用及分离条件的局部改动。Lean 由这些数据推出真解之间的可达性和满射性。定理没有把全局分类结论作为输入。

## 5. 如何复核

项目使用 Lean 4.19.0 和 mathlib 的 `v4.19.0` 标签。解压后在含 `lakefile.toml` 的目录中运行以下命令。首次获取依赖需要网络、Git、Elan 及 Bash。

```bash
lake update
lake exe cache get
bash verify.sh
```

`verify.sh` 逐个重编译项目模块，使用临时的空输出目录，任何 Lean 警告均按错误处理。然后运行 `Audit.lean`，遍历项目模块的安全声明并检查传递公理依赖。允许的集合只有 `propext`、`Classical.choice`、`Quot.sound`。有限枚举用 `decide +kernel`。两个独立小例子见 `Examples.lean`，分别给出三阶循环群的奇圈生成性和二阶循环群平凡系数的非零 $H_1$。

如需在编辑器中使用项目或重新打印定理类型，可再执行

```bash
lake build
lake env lean Statements.lean
lake env lean Audit.lean
```

本次实测通过本地同版本 mathlib 及其依赖缓存运行 `bash verify.sh`。`verification.log` 首行的 Lake 提示来自本地路径与发布配置的 Git 来源差异。压缩包排除了本机路径清单和编译缓存。`Statements.txt` 是 Lean 直接打印的接口，显示中的省略号来自打印器。`SHA256SUMS` 用于核对解压后的项目文件。
