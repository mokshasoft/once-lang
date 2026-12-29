{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Passes.WalkDecided where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Expr
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Passes.WalkDecided._.LF
d_LF_7 a0 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.LTy
d_LTy_9 a0 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.Defs
d_Defs_24 a0 a1 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.LF∙
d_LF'8729'_28 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_28 ~v0 = du_LF'8729'_28
du_LF'8729'_28 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_28
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Passes.WalkDecided._.LTm
d_LTm_30 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_30 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.Tm
d_Tm_34 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.shapeF
d_shapeF_36 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_36 ~v0 = du_shapeF_36
du_shapeF_36 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_36
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.VCode.Passes.WalkDecided._.Key
d_Key_176 a0 a1 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv
d_RecInv_1810 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv.G
d_G_1826 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_G_1826 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_G_1824
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv.L
d_L_1828 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Layered_1320
d_L_1828 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_L_1826
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv.c
d_c_1830 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1830 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_c_1832
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv.nilS
d_nilS_1832 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1832 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv.nodeS
d_nodeS_1834 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeS_1834 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv.wA
d_wA_1836 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172
d_wA_1836 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_wA_1828
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.RecInv.z
d_z_1838 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1838 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_z_1830
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.recursion?
d_recursion'63'_1842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864
d_recursion'63'_1842 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
-- Once.LinCore.VCode.Passes.WalkDecided._.flatL
d_flatL_1846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_flatL_1846 ~v0 = du_flatL_1846
du_flatL_1846 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_flatL_1846
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
-- Once.LinCore.VCode.Passes.WalkDecided._.kidsOf
d_kidsOf_1848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_1848 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
-- Once.LinCore.VCode.Passes.WalkDecided._.SV
d_SV_1854 a0 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.wsz
d_wsz_1900 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_1900 ~v0 = du_wsz_1900
du_wsz_1900 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_1900 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT
d_CovT_1908 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.c
d_c_1922 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1922 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_c_2580
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.es
d_es_1924 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_es_1924 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_es_2588
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.fG
d_fG_1926 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_1926 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_fG_2574
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.fr′
d_fr'8242'_1928 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Integer
d_fr'8242'_1928 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_fr'8242'_2604
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.kE
d_kE_1930 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_1930 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.kidV
d_kidV_1932 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_1932 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.kids
d_kids_1934 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_1934 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.nilS
d_nilS_1936 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1936 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.nodeT
d_nodeT_1938 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_1938 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.p
d_p_1940 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Integer
d_p_1940 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_p_2592
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.qs
d_qs_1942 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  [Integer]
d_qs_1942 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_qs_2594
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.s
d_s_1944 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_s_1944 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_s_2586
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.sumE
d_sumE_1946 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sumE_1946 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.tO
d_tO_1948 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_1948 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.tc
d_tc_1950 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_tc_1950 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_tc_2602
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.tcE
d_tcE_1952 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tcE_1952 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.wE
d_wE_1954 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_1954 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CS.CovT.z
d_z_1956 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1956 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_z_2578
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN
d_CovN_1962 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.c
d_c_1972 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1972 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_c_2514
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.cE
d_cE_1974 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_1974 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.fG
d_fG_1976 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_1976 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fG_2508
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.fr
d_fr_1978 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  Integer
d_fr_1978 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fr_2556
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.fs
d_fs_1980 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_1980 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fs_2522
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.fsE
d_fsE_1982 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_1982 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.is
d_is_1984 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_1984 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_is_2554
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.isE
d_isE_1986 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isE_1986 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.isP
d_isP_1988 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_1988 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.kE
d_kE_1990 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_1990 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.kidV
d_kidV_1992 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_1992 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.kids
d_kids_1994 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_1994 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.nilS
d_nilS_1996 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1996 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.nodeE
d_nodeE_1998 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_1998 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.nodeT
d_nodeT_2000 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2000 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.nz
d_nz_2002 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2002 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.ok
d_ok_2004 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2004 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.p
d_p_2006 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  Integer
d_p_2006 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_p_2538
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.qs
d_qs_2008 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  [Integer]
d_qs_2008 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_qs_2540
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.sl
d_sl_2010 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2010 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.tO
d_tO_2012 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2012 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.wE
d_wE_2014 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2014 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.y
d_y_2016 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2016 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_y_2532
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CN.CovN.z
d_z_2018 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2018 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_z_2512
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB
d_CovNB_2024 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.c
d_c_2038 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2038 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_c_2618
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.cE
d_cE_2040 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2040 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.cpE
d_cpE_2042 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cpE_2042 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.fG
d_fG_2044 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2044 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fG_2612
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.fr
d_fr_2046 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_fr_2046 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fr_2660
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.fs
d_fs_2048 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2048 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.fsE
d_fsE_2050 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2050 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.is
d_is_2052 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2052 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_is_2658
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.isP
d_isP_2054 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2054 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.kE
d_kE_2056 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2056 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.kidV
d_kidV_2058 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2058 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.kids
d_kids_2060 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2060 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.nilS
d_nilS_2062 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2062 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.nodeE
d_nodeE_2064 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeE_2064 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.nodeT
d_nodeT_2066 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2066 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.nz
d_nz_2068 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2068 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.ok
d_ok_2070 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2070 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.p
d_p_2072 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Integer
d_p_2072 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.qs
d_qs_2074 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  [Integer]
d_qs_2074 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.sl
d_sl_2076 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2076 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.tO
d_tO_2078 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2078 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.wE
d_wE_2080 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2080 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.y
d_y_2082 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2082 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_y_2636
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CNB.CovNB.z
d_z_2084 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2084 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_z_2616
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP
d_CovP_2090 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.c
d_c_2112 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2112 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_c_2910
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.cE
d_cE_2114 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cE_2114 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.fG
d_fG_2116 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2116 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fG_2904
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.fr
d_fr_2118 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Integer
d_fr_2118 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fr_2976
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.fr₁
d_fr'8321'_2120 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Integer
d_fr'8321'_2120 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fr'8321'_2962
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.fr₂
d_fr'8322'_2122 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Integer
d_fr'8322'_2122 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fr'8322'_2970
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.fs
d_fs_2124 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_fs_2124 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fs_2932
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.fsE
d_fsE_2126 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fsE_2126 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.g
d_g_2128 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Integer
d_g_2128 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_g_2968
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.inr
d_inr_2130 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Bool
d_inr_2130 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_inr_2920
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.is
d_is_2132 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_is_2132 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_is_2974
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.isE
d_isE_2134 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isE_2134 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.isP
d_isP_2136 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isP_2136 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.kE
d_kE_2138 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2138 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.kidV
d_kidV_2140 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2140 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.kids
d_kids_2142 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2142 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.nilS
d_nilS_2144 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2144 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.nodeT
d_nodeT_2146 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2146 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.nz
d_nz_2148 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz_2148 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.o
d_o_2150 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_o_2150 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_o_2924
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.oN
d_oN_2152 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_oN_2152 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.ok
d_ok_2154 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok_2154 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.p
d_p_2156 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Integer
d_p_2156 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_p_2942
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.qs
d_qs_2158 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  [Integer]
d_qs_2158 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_qs_2944
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.rg
d_rg_2160 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Integer
d_rg_2160 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_rg_2960
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.rs
d_rs_2162 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_rs_2162 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_rs_2958
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.rsE
d_rsE_2164 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rsE_2164 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.sl
d_sl_2166 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sl_2166 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.t
d_t_2168 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_t_2168 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_t_2918
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.tO
d_tO_2170 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2170 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.tOwn
d_tOwn_2172 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tOwn_2172 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.ts
d_ts_2174 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_ts_2174 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_ts_2966
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.tsE
d_tsE_2176 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tsE_2176 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.wE
d_wE_2178 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2178 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.y
d_y_2180 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_y_2180 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_y_2922
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.CP.CovP.z
d_z_2182 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2182 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_z_2908
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.V
d_V_2198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_V_2198 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
      (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
-- Once.LinCore.VCode.Passes.WalkDecided._.NCTY
d_NCTY_2200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_NCTY_2200 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
      (coe v2) (coe v3)
      (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT
d_CovT_2204 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.c
d_c_2212 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_2212 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_c_2580
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.es
d_es_2214 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774]
d_es_2214 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_es_2588
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.fG
d_fG_2216 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280
d_fG_2216 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_fG_2574
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.fr′
d_fr'8242'_2218 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Integer
d_fr'8242'_2218 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_fr'8242'_2604
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.kE
d_kE_2220 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kE_2220 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.kidV
d_kidV_2222 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kidV_2222 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.kids
d_kids_2224 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kids_2224 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.nilS
d_nilS_2226 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_2226 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.nodeT
d_nodeT_2228 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeT_2228 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.p
d_p_2230 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Integer
d_p_2230 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_p_2592
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.qs
d_qs_2232 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  [Integer]
d_qs_2232 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_qs_2594
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.s
d_s_2234 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_s_2234 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_s_2586
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.sumE
d_sumE_2236 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sumE_2236 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.tO
d_tO_2238 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tO_2238 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.tc
d_tc_2240 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_tc_2240 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_tc_2602
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.tcE
d_tcE_2242 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tcE_2242 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.wE
d_wE_2244 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_wE_2244 = erased
-- Once.LinCore.VCode.Passes.WalkDecided._._.CovT.z
d_z_2246 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_2246 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_z_2578
      (coe v0)
-- Once.LinCore.VCode.Passes.WalkDecided._.plainE
d_plainE_2252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_plainE_2252 ~v0 ~v1 ~v2 ~v3 = du_plainE_2252
du_plainE_2252 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_plainE_2252
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Expr.du_plainE_2432
-- Once.LinCore.VCode.Passes.WalkDecided._.ownC
d_ownC_2268 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Bool
d_ownC_2268 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11
  = du_ownC_2268 v8 v11
du_ownC_2268 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Bool
du_ownC_2268 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_s_2586
                   (coe v2)))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Bool.ListAction.du_all_18 (coe du_plainE_2252)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_es_2588
                      (coe v2)))
                (coe
                   MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_6730
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
                            (coe v0))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_p_2592
                            (coe v2)))
                      (coe
                         addInt (coe (1 :: Integer))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_p_2592
                            (coe v2))))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.lentC
d_lentC_2288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Bool
d_lentC_2288 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_lentC_2288 v11
du_lentC_2288 ::
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.T_CovT_2518 ->
  Bool
du_lentC_2288 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_s_2586
                   (coe v1)))
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_all_18 (coe du_plainE_2252)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.d_es_2588
                   (coe v1)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.ownI
d_ownI_2304 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
d_ownI_2304 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_ownI_2304 v0 v1 v2 v3 v4 v5 v7 v8 v9 v10
du_ownI_2304 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
du_ownI_2304 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_rinv_1838 v10 v11 v12 v13 v14
        -> case coe v11 of
             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_layered_1324 v18
               -> let v20 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
                  coe
                    (case coe v12 of
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176
                         -> case coe v7 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v22
                                -> case coe v22 of
                                     MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                       -> coe
                                            du_byN_2326 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                            (coe v5) (coe v6) (coe v10) (coe v18) (coe v8)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628
                                               (coe
                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                  (coe v0))
                                               (coe v4) (coe v6)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                     (coe v10))
                                                  (coe v7))
                                               (coe v7) (coe v5) (coe v8)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                                  (coe v6))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                           (coe v0))
                                                        (coe v10) (coe (0 :: Integer))))))
                                     _ -> coe v20
                              _ -> coe v20
                       _ -> coe v20)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._._.byN
d_byN_2326 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_byN_2326 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 ~v11 ~v12 ~v13 ~v14
           v15
  = du_byN_2326 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v15
du_byN_2326 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_byN_2326 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             du_ownC_2268 (coe v7)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_covT'63'_2860
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3))
                (coe d_NCTY_2200 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
                (coe v5) (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                (coe v7) (coe v9)
                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v6))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.mapC
d_mapC_2348 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  Bool
d_mapC_2348 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_mapC_2348 v10
du_mapC_2348 ::
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.T_CovN_2440 ->
  Bool
du_mapC_2348 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Data.Bool.ListAction.du_all_18
             (coe
                (\ v2 ->
                   coe
                     du_plainE_2252
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_changed_7496
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_p_2538
                   (coe v1))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_qs_2540
                   (coe v1))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.d_fs_2522
                   (coe v1)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.mapF
d_mapF_2372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_mapF_2372 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 ~v12
  = du_mapF_2372 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11
du_mapF_2372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Bool -> Bool
du_mapF_2372 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = let v11 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v9 of
         MAlonzo.Code.Agda.Builtin.Bool.C_true_10
           -> case coe v10 of
                MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                  -> coe
                       du_mapC_2348
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.Cover.du_covN'63'_2718
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                          (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe d_NCTY_2200 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
                          (coe v5) (coe v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                   (coe v7))))
                          (coe v7) (coe v8)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v6))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_flat'45'of_1298
                             (coe v7)))
                _ -> coe v11
         _ -> coe v11)
-- Once.LinCore.VCode.Passes.WalkDecided._.mapE
d_mapE_2410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_mapE_2410 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10
  = du_mapE_2410 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10
du_mapE_2410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
du_mapE_2410 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             du_mapF_2372 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
                (coe v7))
             (coe
                ltInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.List.Base.du_length_268
                   (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                      (coe v7) (coe (0 :: Integer)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.mapW
d_mapW_2434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_mapW_2434 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v11 v12
           -> case coe v11 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v14 v15
                                -> case coe v14 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                       -> coe
                                            du_mapE_2410 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v7) (coe v12) (coe v9)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer.du_eqF'63'_52
                                               (coe v12) (coe v15))
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         _ -> coe v10)
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneC
d_pruneC_2460 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Bool
d_pruneC_2460 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10
  = du_pruneC_2460 v8 v10
du_pruneC_2460 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Bool
du_pruneC_2460 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_all_18
                (coe
                   (\ v3 ->
                      coe
                        du_plainE_2252
                        (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_changed_7496
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_p_2942
                      (coe v2))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_qs_2944
                      (coe v2))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fs_2932
                      (coe v2))))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_plainE_2252
                   (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_t_2918
                      (coe v2)))
                (coe
                   MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cellOff_6730
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_wCT_2306
                            (coe v0))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_p_2942
                            (coe v2)))
                      (coe
                         addInt (coe (1 :: Integer))
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_p_2942
                            (coe v2))))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneF
d_pruneF_2484 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_pruneF_2484 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 ~v12
  = du_pruneF_2484 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11
du_pruneF_2484 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Bool -> Bool
du_pruneF_2484 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = let v11 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v9 of
         MAlonzo.Code.Agda.Builtin.Bool.C_true_10
           -> case coe v10 of
                MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                  -> coe
                       du_pruneC_2460 (coe v7)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.du_covP'63'_3576
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                          (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe d_NCTY_2200 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
                          (coe v5) (coe v6)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                   (coe v7))))
                          (coe v7) (coe v8)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v6))
                          (coe v10)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_flat'45'of_1298
                             (coe v7)))
                _ -> coe v11
         _ -> coe v11)
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneE
d_pruneE_2522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_pruneE_2522 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10
  = du_pruneE_2522 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10
du_pruneE_2522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
du_pruneE_2522 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             du_pruneF_2484 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
                (coe v7))
             (coe
                ltInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.List.Base.du_length_268
                   (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                      (coe v7) (coe (0 :: Integer)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneW
d_pruneW_2546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_pruneW_2546 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v11 v12
           -> case coe v11 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v14 v15
                                -> case coe v14 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                       -> coe
                                            du_pruneE_2522 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v7) (coe v12) (coe v9)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer.du_eqF'63'_52
                                               (coe v12) (coe v15))
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         _ -> coe v10)
-- Once.LinCore.VCode.Passes.WalkDecided._.ownR
d_ownR_2574 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_ownR_2574 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11
  = du_ownR_2574 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
du_ownR_2574 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  Bool
du_ownR_2574 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             du_ownI_2304 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v7) (coe v8) (coe v9)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_rec'45'inv_1856
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v4) (coe v5) (coe v7) (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                   (coe v8))
                (coe v8) (coe v9))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe
                d_mapW_2434 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9))
             (coe
                d_pruneW_2546 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.mapCB
d_mapCB_2606 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Bool
d_mapCB_2606 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
  = du_mapCB_2606 v11
du_mapCB_2606 ::
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.T_CovNB_2544 ->
  Bool
du_mapCB_2606 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Data.Bool.ListAction.du_all_18
             (coe
                (\ v2 ->
                   coe
                     du_plainE_2252
                     (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_p_2642
                   (coe v1))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_qs_2644
                   (coe v1))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.d_fs_2626
                   (coe v1)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.mapFB
d_mapFB_2630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_mapFB_2630 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 ~v12
  = du_mapFB_2630 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11
du_mapFB_2630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Bool -> Bool
du_mapFB_2630 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = let v11 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v9 of
         MAlonzo.Code.Agda.Builtin.Bool.C_true_10
           -> case coe v10 of
                MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                  -> coe
                       du_mapCB_2606
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverB.du_covNB'63'_2828
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                          (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe d_NCTY_2200 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
                          (coe v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v7))))
                             (coe v6))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                   (coe v7))))
                          (coe v7) (coe v8)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v6))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_flat'45'of_1298
                             (coe v7)))
                _ -> coe v11
         _ -> coe v11)
-- Once.LinCore.VCode.Passes.WalkDecided._.mapEB
d_mapEB_2668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_mapEB_2668 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10
  = du_mapEB_2668 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10
du_mapEB_2668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
du_mapEB_2668 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             du_mapFB_2630 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
                (coe v7))
             (coe
                ltInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.List.Base.du_length_268
                   (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                      (coe v7) (coe (0 :: Integer)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.mapWB
d_mapWB_2692 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_mapWB_2692 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v11 v12
           -> case coe v11 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v14 v15
                                -> case coe v14 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                       -> coe
                                            du_mapEB_2668 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v7) (coe v12) (coe v9)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer.du_eqF'63'_52
                                               (coe v12) (coe v15))
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         _ -> coe v10)
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneCB
d_pruneCB_2720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Bool
d_pruneCB_2720 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11
  = du_pruneCB_2720 v0 v8 v11
du_pruneCB_2720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.T_CovP_2810 ->
  Bool
du_pruneCB_2720 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.ListAction.du_all_18
                (coe
                   (\ v4 ->
                      coe
                        du_plainE_2252
                        (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_words_7464
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_p_2942
                      (coe v3))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_qs_2944
                      (coe v3))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fs_2932
                      (coe v3))))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_plainE_2252
                   (MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_t_2918
                      (coe v3)))
                (coe
                   MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                   (coe
                      MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
                      (coe
                         (\ v4 ->
                            MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_src_7438
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.d_fs_2932
                                    (coe v3))
                                 (coe v4))
                              (coe v4)))
                      (coe
                         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                         (coe
                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                         (coe v1) (coe (0 :: Integer))))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneFB
d_pruneFB_2746 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_pruneFB_2746 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 ~v12
  = du_pruneFB_2746 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11
du_pruneFB_2746 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Bool -> Bool
du_pruneFB_2746 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = let v11 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v9 of
         MAlonzo.Code.Agda.Builtin.Bool.C_true_10
           -> case coe v10 of
                MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                  -> coe
                       du_pruneCB_2720 (coe v0) (coe v7)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.du_covP'63'_3576
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                          (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe d_NCTY_2200 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
                          (coe v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v7))))
                             (coe v6))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                   (coe v7))))
                          (coe v7) (coe v8)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v6))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_flat'45'of_1298
                             (coe v7)))
                _ -> coe v11
         _ -> coe v11)
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneEB
d_pruneEB_2784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_pruneEB_2784 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10
  = du_pruneEB_2784 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10
du_pruneEB_2784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
du_pruneEB_2784 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
        -> coe
             du_pruneFB_2746 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v5) (coe v6) (coe v7) (coe v8)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.du_flatL_896
                (coe v7))
             (coe
                ltInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.List.Base.du_length_268
                   (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                      (coe v7) (coe (0 :: Integer)))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.pruneWB
d_pruneWB_2808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_pruneWB_2808 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = let v10 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v11 v12
           -> case coe v11 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v14 v15
                                -> case coe v14 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                       -> coe
                                            du_pruneEB_2784 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v5) (coe v7) (coe v12) (coe v9)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWrite.SameLayer.du_eqF'63'_52
                                               (coe v12) (coe v15))
                                     _ -> coe v10
                              _ -> coe v10
                       _ -> coe v10
                _ -> coe v10
         _ -> coe v10)
-- Once.LinCore.VCode.Passes.WalkDecided._.lentI
d_lentI_2834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
d_lentI_2834 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9 v10
  = du_lentI_2834 v0 v1 v2 v3 v4 v5 v7 v8 v9 v10
du_lentI_2834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
du_lentI_2834 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_rinv_1838 v10 v11 v12 v13 v14
        -> case coe v11 of
             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_layered_1324 v18
               -> let v20 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
                  coe
                    (case coe v12 of
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_w'45'bt_1176
                         -> case coe v7 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v22
                                -> case coe v22 of
                                     MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                       -> coe
                                            du_byN_2856 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                            (coe v5) (coe v6) (coe v10) (coe v18) (coe v8)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_normal_1628
                                               (coe
                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                  (coe v0))
                                               (coe v4)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                        (coe v10))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                           (coe v10))))
                                                  (coe v6))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                        (coe v10)))
                                                  (coe v7))
                                               (coe v7) (coe v5) (coe v8)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                           (coe v10))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                                              (coe v10))))
                                                     (coe v6)))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_layIn_854
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                           (coe v0))
                                                        (coe v10) (coe (0 :: Integer))))))
                                     _ -> coe v20
                              _ -> coe v20
                       _ -> coe v20)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._._.byN
d_byN_2856 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_byN_2856 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 ~v11 ~v12 ~v13 ~v14
           v15
  = du_byN_2856 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v15
du_byN_2856 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_byN_2856 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             du_lentC_2288
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.TreeWalk.CoverSum.du_covT'63'_2860
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3))
                (coe d_NCTY_2200 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
                (coe v5)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7))))
                   (coe v6))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v7)))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                (coe v7) (coe v9)
                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v6))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.lentR
d_lentR_2880 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_lentR_2880 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11
  = du_lentR_2880 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
du_lentR_2880 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Recursion_864 ->
  Bool
du_lentR_2880 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             du_lentI_2834 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v7) (coe v8) (coe v9)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_rec'45'inv_1856
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v4) (coe v5)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v6)
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v6)))
                   (coe v7))
                (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758 (coe v6))
                   (coe v8))
                (coe v8) (coe v9))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe
                d_mapWB_2692 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9))
             (coe
                d_pruneWB_2808 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.WalkDecided._.keyOK
d_keyOK_2900 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_keyOK_2900 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v7 v8 v9 v13
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v14 v15 v16
                  -> case coe v14 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v17
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2712
                                        (coe
                                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                           (coe v0))
                                        (coe v4)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v7
                                           v8 v9 v13))
                                     (coe
                                        du_ownR_2574 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
                                        (coe v9) (coe v18) (coe v17) (coe v16) (coe v13)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
                                           (coe
                                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                              (coe v0))
                                           (coe v7) (coe v17)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                              (coe v18) (coe v16))
                                           (coe v16) (coe v9) (coe v18) (coe v13)))
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v7 v8 v9 v14
           -> case coe v4 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v15 v16 v17
                  -> case coe v15 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
                         -> case coe v18 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                                -> case coe v19 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v21
                                       -> coe
                                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2712
                                               (coe
                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                                  (coe v15)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                  (coe v17))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                                  v7 v8 v9 v14))
                                            (coe
                                               du_lentR_2880 (coe v0) (coe v1) (coe v2) (coe v3)
                                               (coe v7) (coe v9) (coe v21) (coe v20) (coe v17)
                                               (coe v14)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.d_recursion'63'_1160
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                     (coe v0))
                                                  (coe v7)
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                        (coe v21) (coe v19))
                                                     (coe v20))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                        (coe v21))
                                                     (coe v17))
                                                  (coe v17) (coe v9) (coe v21) (coe v14)))
                                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                                     _ -> coe v6
                              _ -> coe v6
                       _ -> coe v6
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v6)
-- Once.LinCore.VCode.Passes.WalkDecided._.walkCov?
d_walkCov'63'_2922 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_walkCov'63'_2922 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v4 ->
            d_keyOK_2900
              (coe v0) (coe v1) (coe v2) (coe v3)
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe d_V_2198 (coe v0) (coe v1) (coe v2) (coe v3)))
