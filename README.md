# 正多边形的全等分割

本仓库收录讲义正文（Typst 源码与成品 PDF）以及配套的研究稿、验证脚本和交互式图例。

## 仓库结构

- `polygon-dissections.typ`：正文与 Typst 排版源码
- `figs/`：正文插图（PNG / SVG），被 `polygon-dissections.typ` 引用
- `polygon-dissections.pdf`：编译好的讲义成品（第六版，40 页）
- `charts.py`：部分插图（SVG）的重绘脚本（可选，编译不依赖它）
- `proofs/`：附录引用的 13 份研究稿 PDF
- `verify/`：计算证书与验证脚本（Python 标准库为主），`logs/` 为初版运行输出
- `labs/`：可在浏览器中直接打开的 HTML 交互式图例
- `PolygonHomology/`：第 4 章交换同调的 Lean 4 形式化验证项目（mathlib `v4.19.0`，详见该目录内的 `README.md`）

## 编译讲义

请保留 `polygon-dissections.typ` 与 `figs/` 的相对位置。

环境要求：

- Typst 0.15.1（官方最新版本为 0.15.1，资料包原说明中的 0.15.2 系笔误）
- 中文字体：Noto Serif CJK SC、Noto Sans CJK SC
- 西文字体：Libertinus Serif

在本目录运行：

```sh
typst compile polygon-dissections.typ
```

注意：默认输出 `polygon-dissections.pdf` 会覆盖仓库内随附的成品 PDF；如需保留原文件，请先备份或指定输出路径，例如 `typst compile polygon-dissections.typ build.pdf`。如需重新生成部分 SVG 插图，可运行 `python3 charts.py`。

## 阅读与复算指引

更详细的阅读顺序说明、`labs/` 各图例用途、`verify/` 各脚本的验证范围及参数搜索用法，见 [research-README.md](research-README.md)（摘自原研究资料包的 `README.md`；其中提到的 `source/` 对应本仓库根目录，插图目录为 `figs/`）。
