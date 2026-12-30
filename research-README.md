# 正多边形的全等分割

从 polygon-dissections-v6.pdf 开始阅读。第 2、3 页概括主要结果，蓝色节号可跳转到证明。第 4 页目录可跳到各节，正文中的蓝色方括号编号链接到末尾的研究稿索引。

## 讲义版

第 1、2 章由覆盖方程引出几何构造。第 3、4 章从两套分割的差引入交换同调。第 5 章讨论十二边形窄带，§5.3 的稠密性只在指定的窄带族内成立。第 6 章把七边形的形式条带判据与几何实现区分开来。第 7 章讨论交换的极限及可测填充。推论 7.1.2 和 7.1.3 给出窄带族面积代价与约化同调的结论。猜想 6.4.1 和 7.1.1 尚未证明，程序证书和已公开的 Lean 证明都不覆盖这两个猜想。

§6.4 与 §7.2 引用 dtq1997 的项目 [OddFour](https://github.com/dtq1997/polygon-dissection/tree/main/OddFour) 内的不同环节。查阅时可先读 [Pattern](https://github.com/dtq1997/polygon-dissection/blob/main/OddFour/Pattern.lean) 的局部修改，再读 [Paint](https://github.com/dtq1997/polygon-dissection/blob/main/OddFour/Paint.lean) 的有限着色与 [Matching](https://github.com/dtq1997/polygon-dissection/blob/main/OddFour/Matching.lean) 的逐色消除。待补证的问题涉及边界和任意输入，见 [Recursion](https://github.com/dtq1997/polygon-dissection/blob/main/OddFour/Recursion.lean) 和 [FoldWord](https://github.com/dtq1997/polygon-dissection/blob/main/OddFour/FoldWord.lean) 中可供使用的几何构造。链接按 main 分支给出，内容可能更新。

## 看图

解压后，在浏览器中打开 labs 下的 HTML 文件。

| 文件 | 用途 |
|---|---|
| folded_twelve.html | 单幅图中的接缝传播，理解 37 个标记点 |
| exchange_lab.html | 两幅图之间的 37 组交换与交替路线 |
| polygon_lab.html | 比较两轮摆放与不同原型 |
| fan_lab.html | 奇数 m 的九边扇区构造 |
| two_positions.html | 两位置模型的三个比例 |
| glide_lab.html | 滑移反射、加圈、九边形的轮廓交换 |
| pentagon_gallery.html | 六个偏心参数的五边形四等分 |
| rotation_gallery.html | 对比同一中心下的两个旋转角 |

## 重算

进入 verify 目录。建议 Python 3.11 或更新版本，请保留断言。下列检查只需标准库。

```bash
python check_new.py
python pentagon_verify.py
python orbit_examples.py
python folded_twelve.py
python polygon_proofs.py
python exchange_verify.py
python mirror_verify.py
python reflection_verify.py
python fan_certificate.py
python two_positions.py
python glide_tiles.py
```

- check_new.py 校验初版搜索得到的 pentagon-new.json。它先检查每一胞的有向严格凸性，再检查四个像的有向边界之和。旧证书在 pentagon_verify.py 中，选中胞数可以不同。
- orbit_examples.py 的默认检查只使用七、九边形有关的局部胞，两个多边形的全图没有重新验证。五边形部分包含六组全图及局部障碍检查。
- glide_tiles.py 对有限范围的宽度界做整数区间验证，对若干插图另做浮点检查。无限族的证明见原稿。
- two_positions.py 采用默认检查，不重跑可选的大规模计数。
- logs 记录初版运行的输出。程序校验特定命题的有限部分，不能替代使用群同调等方法的一般证明。

### 从参数搜索

```bash
python -m pip install numpy z3-solver
python check_grid.py
python pentagon_search.py -1 3 9 --output another.json
```

check_grid.py 复核正文§1.4 的网格规模和示例方程。单元编号取决于程序中的遍历顺序。浮点坐标只用来辨认网格上的变量，几何正确性由独立的整数验证器判定。初版使用 NumPy 2.3.5 与 Z3 5.5.0。求解器的不同版本可能选中不同单元。参数依次表示 λ 的常数项、τ 的系数与网格深度。输出文件需为新文件。

### 修改正文

source/notes.typ 使用 Typst 排版，fig 目录随附正文实际引用的图形。需安装 Noto Serif CJK SC、Noto Sans CJK SC 字体。使用 Typst 0.15.2 排版，进入 source 后运行以下命令。

```bash
typst compile notes.typ edited.pdf
```

如需重画参数轨道、立方体及环面插图，在 source 目录中运行 python charts.py 即可。编译正文可直接用包内成图。

## 范围

drafts 目录保存 13 份研究稿，相关项目统一用公开账号 dtq1997 署名。旧稿记录了问题演进，后续稿解决了部分早期疑问。特别是 exchange_classes.pdf 中的平移同调不能判定形式交换等价性，补充结论见 lifting_obstruction.pdf 和 polygon_homology_scope.pdf。不同原稿的符号和坐标归一化各自独立。正文问题 5.3.3 所述的窄带消去问题仍然开放。
