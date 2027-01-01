# 4色の三角形ラムゼー数の上限59を検査する

この資料には、Lean の帰着、有限検査のプログラム、検査した入力の一覧を収めた。外部の計算を含む。Lean カーネルだけで上限59を証明したという意味ではない。導出の要点と再現方法を以下に記す。作業用の未公開資料。

[59頂点の検査完了](五十九点の検査完了.md) に、最後に残った辺の形と、十群の検査の内訳を記した。

## 何を確かめるか

4色で完全グラフの辺を塗り、単色三角形が一つもないと仮定する。`Schur.Bound 4 58` はこのとき頂点数が58以下という命題。色名と頂点は相異なる自然数とし、実際の定義は [Schur.lean](Lean/Schur.lean) にある。59点を排除すれば、それ以上は任意の59点に制限して排除できる。

[WindowChecks.lean](Lean/WindowChecks.lean) の `Schur.fromWindowChecks` は十個の仮定からこの命題を示す。うち SAT の五群を検査済みの反証と配置のリストに置き換えたのが [LedgerFinal.lean](Lean/LedgerFinal.lean) の `Schur.Join.Source.Ledger.fromRecords`。これは条件付きの定理である。仮定は `#check` で読める。公理の一覧に未知の公理がないという事実だけでは、定理の引数を満たしたことにはならない。

|五群の記号|配置の意味|必要な識別子の個数|
|---|---|---:|
|nm|複数色で次数が高い受け手、16|8,260|
|x|複数色で次数が高い受け手、15|17,478|
|5|平らな15、5人と5人|19,674|
|4|平らな15、4人と5人|16,680|
|p|一色16|115,905|

識別子の総数は177,997。一つの式で複数の配置を覆うことがある。入力の件数や、彩色の同型類の個数とは異なる。残る五群は混合した15行15列と15行16列が各4組、共通色で79本、78本、重み付き16行が各664組。こちらは長方形を全探索する。旧版の13人の補助検査は [ClanFinal.lean](Lean/ClanFinal.lean) の帰着により不要。

[ResidualInput.lean](Lean/ResidualInput.lean) の `Schur.afterEight` では p と4を除く八つの仮定だけを用いる。するとどんな59点の反例にも、その二つの検査が対象にする辺の少なくとも一方が現れ、受け手の次数は辺の色で14、全ての色で14以上になる。[FiniteWindow.lean](Lean/FiniteWindow.lean) は `Bound` と通常の有限行列での命題の同値性を証明する。`ramsey59FromChecks` と `ramsey59FromRecords` は計算結果の仮定を明記して、任意の59行59列の四色行列で、狭義上三角部分に単色三角形があることを結論とする。

[九条件を使った場合](五十九点で一色十六を排除し残る辺を指定する.md) は p を加えて4だけを残す。`Nine.toShort` は、次数16の人と、その色で低く単独型でない人を選べば、二人をつなぐ長さ2の道の後半に4が現れることを示す。`finishSeparate` で SAT 最初の四群と最後の4の記録を別々に検査できる。

別の含意は [SchurFrom59.lean](Lean/Standalone/SchurFrom59.lean) だけで確認できる。4色で59点に単色三角形が必ずあるなら、七色で同色の和を避けられる区間の長さは12,222以下。ここで区間は1から始まり、同じ数を2回足す場合も禁止する。

## 単独で導出を検査する

[十条件と三条件の読み方](上限59と60の局所条件を一ファイルで読む.md) を参照。局所条件からの含意だけなら、`Lean` ディレクトリで `lean Standalone/Local59.lean` を実行すればよい。標準ライブラリだけを使う。末尾の定理の引数が、なお必要な有限確認の内容を示す。同じ命題の短い版は `lean Standalone/Local59Short.lean` で確認できる。[三色15人で使う交換](三色十五人の十二場合を交換で六つにする.md) も参照。

## 環境とビルド

macOS の標準の clang++ で C++17 を使用。Python 3.11 以降の標準ライブラリ、Homebrew の CaDiCaL 3.1.1 と elan が導入された Apple Silicon が基準環境。Lean の版は `Lean/lean-toolchain` を参照。Mathlib は使わない。SAT のプログラムは `/opt/homebrew/include` と `/opt/homebrew/lib/libcadical.a` を使う。実行前に指定版の Lean が既に入っていることを確認する。Python の最適化オプションと C++ の `NDEBUG` は使わない。

    shasum -a 256 -c SHA256SUMS
    cd Lean
    lake build
    lake env lean Check59.lean
    lake env lean Standalone/SchurFrom59.lean
    cd ../局所
    d=$(mktemp -d)

以下はこの `局所` ディレクトリで順番に実行する。ファイルの上書きを防ぐため、再実行では新たな一時ディレクトリを指定する。ビルド済みのプログラムや LRAT の全バイト列は同梱しない。

## 一覧と生成規則

    shasum -a 256 -c 検査記録/59十群の入力一覧.sha256
    python3 -B tally59.py > "$d/totals"
    cmp "$d/totals" 検査記録/59十群の集計.txt
    python3 -B evidence59.py --ten --digest "$d/inputs.sha256"
    cmp "$d/inputs.sha256" 検査記録/59十群の入力一覧.sha256
    python3 -B auditTwinLean.py --results 検査記録/59共通色78と十四行.tsv 検査記録/59二種類の十六行.tsv
    python3 -B sourceAudit.py nm x 5 4 p --ledger
    python3 -B compareFormula.py nm x 5 4 p

`tally59.py` は記録された数を集計する。`evidence59.py` は全入力の存在、保存した入力を再構成できることと、対象の網羅を調べる。`auditTwinLean.py` は長方形の表の組を Lean の列挙と比較する。`sourceAudit.py` は各式が排除する配置ごとに、制限と頂点番号を Lean で検査し、受理した識別子のリストを多重度まで比較する。`compareFormula.py` は初期節をリテラル順まで C++ と Lean の間で直接比較する。ここまでは各式の反証を再生成しない。

## 有限検査を再実行する

まず短い動作確認を行う。

    ../Lean/.lake/build/bin/ledgercheck test
    python3 -B pairedTests.py
    python3 -B paired59.py nm x 5 4 p --sample 1 --per-method --keys "$d/exampleKeys" --out "$d/examples.tsv" --jobs 2
    python3 -B rerunWindows.py --sample --jobs 2 --out "$d/someWindows.tsv"

全件を再現する場合は次を実行する。相当の CPU 時間を要する。並列数はメモリに合わせる。

    python3 -B paired59.py nm x 5 4 p --fold --all --keys "$d/allKeys" --out "$d/allProofs.tsv" --jobs 4
    python3 -B rerunWindows.py --all --jobs 4 --out "$d/allWindows.tsv"
    python3 -B rerunWindows.py --verify "$d/allWindows.tsv"

`paired59.py` は同じ入力に配置の検査と反証の検査を結び付ける。CaDiCaL が生成した反証をパイプで Lean の実行ファイルに渡す。空節を導けた場合にだけ受理した配置を出力し、五群ごとに要求リストと比較する。`--fold` は nm で同一の入力バイト列をまとめ、各配置の検査を保持する。外すと個別に解き直す。`--sample` と `--shard` は部分検査である。実行記録の元の長さ、時間、ハッシュは証明の代用にならない。

`rerunWindows.py` は元の行に応じて証明で許された分岐規則の一つを採り、候補を生成し直す。各組の全探索の結論と深さ別の数を照合する。`--prior` で既に終えた分を再利用し、`--verify` に複数の記録を渡せば重複と欠落も検出する。機種やソート順が変わると、全件解なしでも途中の節点数が変わることがある。違いを認めた場合は比較を止めて調べる。

### SAT の再生成を分割するとき

一例として nm を二回に分ける場合は次のように実行する。全件を一度に実行した場合はこの節を省ける。

    python3 -B paired59.py nm --fold --shard 0 2 --keys "$d/k0" --out "$d/r0" --jobs 4
    python3 -B paired59.py nm --fold --shard 1 2 --keys "$d/k1" --out "$d/r1" --jobs 4
    python3 -B joinPaired.py nm --fold --piece "$d/r0" "$d/k0" --piece "$d/r1" "$d/k1"

最後の行は、各回に出力した記録と識別子を再結合して、要求された全識別子との多重集合の一致を調べる。個々の反証の検査は各回の `paired59.py` で行う。集計だけでは反証の再生成を代替できない。

### 長い入力から順に反証を検査する場合

同じ検査器を使って、長い反証が記録された式から順に解き直す選択肢がある。次は nm の全件を実行して照合する例である。

    python3 -B pairedFlow.py nm --fold --all --jobs 3 --keys "$d/bySize" --out "$d/bySize.tsv"
    python3 -B joinPaired.py nm --fold --piece "$d/bySize.tsv" "$d/bySize"

個別の入力を指定して検査する例も示す。一色16の最後の58配置を受け持った式である。

    python3 -B pairedFlow.py p --pick p:3-2:5943 --jobs 1 --keys "$d/lastP" --out "$d/lastP.tsv"

各入力で検査したキーをそのつど記録する。途中から `--skip` で完了分を除いた実行は常に部分検査である。この場合は各回の記録を全て `--piece` として指定し、最後に全件の網羅を照合する。

## 同梱した追加検査の記録を照合する

    r=検査記録/59複数色十六の全再生成
    python3 -B joinPaired.py nm --fold --piece "$r/再生成.tsv" "$r/keys"
    r=検査記録/59四人と五人の最後の二件
    python3 -B joinPaired.py 4 --partial --piece "$r/再生成.tsv" "$r/keys"
    r=検査記録/59二群の方式別標本
    python3 -B joinPaired.py p 4 --partial --piece "$r/再生成.tsv" "$r/keys"
    python3 -B rerunWindows.py --family m15 m16 two --verify 検査記録/59に使う混合15列の全再照合.tsv 検査記録/60に使う混合16列の全再照合.tsv 検査記録/59共通色78の全再照合.tsv

ここで `nm` は全件、4の最後の二件と二群の方式別標本は部分検査である。長方形については指定した三群の全件を照合する。検査記録には反証本体を含めていない。最後の二件の反証を生成し直すコマンドは次の通り。

    python3 -B pairedFlow.py 4 --pick 4:star9w1:1606 4:star9w1:11827 --jobs 2 --keys "$d/tailKeys" --out "$d/tail.tsv"

## 信頼する部分

Lean で証明したのは、定義した条件からの数学的な含意である。本計算では C++ が反証をその場で読み、一つずつ単位伝播を確認した。上の再生成コマンドでは別に Lean でコンパイルした検査器が読む。実行時の復号と入出力、長方形のプログラムによる探索の網羅、コンパイラと実行環境が信頼する部分として残る。補助的な [PatchFinal.lean](Lean/PatchFinal.lean) の定理は混合した15行の二検査を部分表の検査で置き換えられることを示す。[別の手順と8組の再検査](五十九点で混合する十五行を部分表から再検査する.md) に、部分表の不採用理由の照合記録もある。標準の再現経路では [oneSide15.cpp](局所/oneSide15.cpp) を使う。

## 60人の上限を先に確認する場合

[一人を選んで除く三群版](六十人から一人を選んで除き三検査に帰着.md) は x、5 と混合した16列の四組だけで、60人の排除と七色シューア数12,433以下を導く。59人全体の排除を前提にしない。
