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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.LentInversion where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Recognise.LentInversion._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.LF∙
d_LF'8729'_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_74 ~v0 = du_LF'8729'_74
du_LF'8729'_74 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_74
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.shapeF
d_shapeF_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_414 ~v0 = du_shapeF_414
du_shapeF_414 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_414
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.MonoidFold
d_MonoidFold_778 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.monoidFold?
d_monoidFold'63'_784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_monoidFold'63'_784 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.natFold?
d_natFold'63'_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_natFold'63'_786 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_natFold'63'_1160
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.BLIST
d_BLIST_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_BLIST_796 ~v0 = du_BLIST_796
du_BLIST_796 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_BLIST_796
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_BLIST_1054
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.BOOL
d_BOOL_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_BOOL_798 ~v0 = du_BOOL_798
du_BOOL_798 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_BOOL_798
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_BOOL_1056
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.CaseAlg
d_CaseAlg_800 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.LIST
d_LIST_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_804 ~v0 = du_LIST_804
du_LIST_804 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_804
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.MonoidAlg
d_MonoidAlg_806 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.NAT
d_NAT_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_NAT_810 ~v0 = du_NAT_810
du_NAT_810 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_NAT_810
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.NatAlg
d_NatAlg_812 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.CaseAlg.nilS
d_nilS_828 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_CaseAlg_1070 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_828 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.CaseAlg.unitS
d_unitS_830 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_CaseAlg_1070 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_unitS_830 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.CaseAlg.zeroS
d_zeroS_832 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_CaseAlg_1070 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zeroS_832 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.MonoidAlg.addS
d_addS_836 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addS_836 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.MonoidAlg.consS
d_consS_838 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consS_838 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.MonoidAlg.genS
d_genS_840 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978
d_genS_840 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.d_genS_1050
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.MonoidAlg.nilS
d_nilS_842 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_842 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.NatAlg.addS
d_addS_846 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_NatAlg_1116 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addS_846 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.NatAlg.consS
d_consS_848 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_NatAlg_1116 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consS_848 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.NatAlg.nilS
d_nilS_850 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_NatAlg_1116 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_850 = erased
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.LentV
d_LentV_854 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.lentRead
d_lentRead_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_lentRead_868 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.d_lentRead_936
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.LentInversion._.lentVia
d_lentVia_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_LentV_880 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_lentVia_870 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.d_lentVia_906
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.LentInversion.LentInv
d_LentInv_892 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_LentInv_892
  = C_lent'45'case_906 |
    C_lent'45'op_920 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_MonoidAlg_1016 |
    C_lent'45'nat_932
-- Once.LinCore.CoreOpt.Recognise.LentInversion.readB
d_readB_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LentInv_892
d_readB_946 v0 v1 v2 v3 v4 v5 ~v6 ~v7
  = du_readB_946 v0 v1 v2 v3 v4 v5
du_readB_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentInv_892
du_readB_946 v0 v1 v2 v3 v4 v5
  = let v6
          = coe
              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_monoidFold'45'inv_2484
              (coe v0) (coe v1)
              (coe
                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_BLIST_1054)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_BLIST_1054)))
                 (coe v2))
              (coe v3) (coe v4)
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_BLIST_1054)
              (coe v5) in
    coe (coe seq (coe v6) (coe C_lent'45'case_906))
-- Once.LinCore.CoreOpt.Recognise.LentInversion.readL
d_readL_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LentInv_892
d_readL_972 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8
  = du_readL_972 v0 v1 v2 v3 v4 v5 v6
du_readL_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentInv_892
du_readL_972 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_monoidFold'45'inv_2484
              (coe v0) (coe v1)
              (coe
                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                       (coe v5))
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                          (coe v5))))
                 (coe v2))
              (coe v3) (coe v4)
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                 (coe v5))
              (coe v6) in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_monoid'45'inv_1178 v14
           -> coe C_lent'45'op_920 v14
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Recognise.LentInversion.readN
d_readN_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LentInv_892
d_readN_998 v0 v1 v2 v3 v4 v5 ~v6 ~v7
  = du_readN_998 v0 v1 v2 v3 v4 v5
du_readN_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentInv_892
du_readN_998 v0 v1 v2 v3 v4 v5
  = let v6
          = coe
              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_natFold'45'inv_2442
              (coe v0) (coe v1)
              (coe
                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                 (coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                       (coe
                          MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098)))
                 (coe v2))
              (coe v3) (coe v4)
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098)
              (coe v5) in
    coe (coe seq (coe v6) (coe C_lent'45'nat_932))
-- Once.LinCore.CoreOpt.Recognise.LentInversion.viaInv
d_viaInv_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_LentV_880 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LentInv_892
d_viaInv_1026 v0 v1 v2 v3 v4 v5 v6 ~v7 v8 ~v9
  = du_viaInv_1026 v0 v1 v2 v3 v4 v5 v6 v8
du_viaInv_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_LentV_880 ->
  T_LentInv_892
du_viaInv_1026 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> case coe v8 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_is'45'blist_882
               -> coe
                    du_readB_946 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_is'45'list_886
               -> case coe v5 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v10 v11
                      -> case coe v11 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v12 v13
                             -> case coe v12 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v14
                                    -> coe
                                         du_readL_972 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                         (coe v14) (coe v6)
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_is'45'nat_888
               -> coe
                    du_readN_998 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.LentInversion.lentRead-inv
d_lentRead'45'inv_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LentInv_892
d_lentRead'45'inv_1064 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8
  = du_lentRead'45'inv_1064 v0 v1 v2 v3 v4 v5 v6
du_lentRead'45'inv_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_LentInv_892
du_lentRead'45'inv_1064 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_viaInv_1026 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.du_lent'63'_892
         (coe v5))
