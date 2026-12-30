# 正多边形等分问题研究

本仓库整理了一些关于正多边形等分问题的研究，详见研究笔记 [polygon-dissections-and-beyond.pdf](polygon-dissections-and-beyond.pdf) 与合集 [Gallery](https://analysis196884.github.io/polygon-dissections-and-beyond/)。

<p align="center">
  <img src="figs/teaser.gif" width="820" alt="正十二边形的两种十六等分与一种十八等分">
  <br>
  <sub>正十二边形的两种十六等分与一种十八等分</sub>
</p>

## 主要内容

1. 如何构造优雅的正多边形等分方案（扇区、格点与滑移反射构造）
2. 局部交换现象：不同等分方案之间能否通过局部交换互相转化，并用同调类刻画由此得到的分类

相关代码与材料：`PolygonHomology/`（第 4 章交换同调的 Lean 4 形式化）、`verify/`（Python 复算脚本）、`proofs/`（研究稿存档）。

## 参考

- [kermanx/regular-polygon-dissections](https://github.com/kermanx/regular-polygon-dissections)：局部交换现象的观察与早期构造实例
- [dtq1997/polygon-dissection](https://github.com/dtq1997/polygon-dissection)：正十二边形九等分原型、[OddFour](https://github.com/dtq1997/polygon-dissection/tree/main/OddFour) 奇数边形四等分修补法，以及 Gallery 的动画编排思路
- Fedor Kuyanov：滑移反射构造思路
