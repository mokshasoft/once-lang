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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion where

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
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.LF
d_LF_72 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.LF∙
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
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.Sig
d_Sig_104 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.Sig.info
d_info_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.Sig.sA
d_sA_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.Sig.sB
d_sB_690 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_690 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isAdd
d_isAdd_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isAdd_778 ~v0 = du_isAdd_778
du_isAdd_778 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isAdd_778
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.m2
d_m2_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_m2_780 ~v0 = du_m2_780
du_m2_780 ::
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_m2_780 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780 v3 v4 v5
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.SV
d_SV_784 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.MonoidFold
d_MonoidFold_842 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.caseFold?
d_caseFold'63'_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_caseFold'63'_850 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_caseFold'63'_1100
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.caseM
d_caseM_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_caseM_852 ~v0 = du_caseM_852
du_caseM_852 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_caseM_852
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_caseM_1110
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.caseOf
d_caseOf_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_caseOf_854 ~v0 = du_caseOf_854
du_caseOf_854 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_caseOf_854
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_caseOf_1078
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.consAt
d_consAt_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_consAt_858 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_consAt_1066
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.consNF
d_consNF_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_consNF_860 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_consNF_954
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.consOf
d_consOf_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consOf_862 ~v0 = du_consOf_862
du_consOf_862 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consOf_862
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_consOf_904
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.constOf
d_constOf_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe Integer
d_constOf_864 ~v0 = du_constOf_864
du_constOf_864 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe Integer
du_constOf_864
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_constOf_868
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.genOf
d_genOf_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
d_genOf_866 ~v0 = du_genOf_866
du_genOf_866 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16
du_genOf_866
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_genOf_872
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.headBase
d_headBase_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_headBase_868 ~v0 = du_headBase_868
du_headBase_868 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
du_headBase_868
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_headBase_860
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.headOK
d_headOK_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 -> Bool
d_headOK_870 ~v0 = du_headOK_870
du_headOK_870 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 -> Bool
du_headOK_870
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_headOK_866
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.inTable
d_inTable_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inTable_872 ~v0 = du_inTable_872
du_inTable_872 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inTable_872
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_inTable_912
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isBool
d_isBool_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isBool_874 ~v0 = du_isBool_874
du_isBool_874 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isBool_874
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isBool_1032
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isBoolF
d_isBoolF_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolF_876 ~v0 = du_isBoolF_876
du_isBoolF_876 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolF_876
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isBoolF_1012
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isBoolLayer
d_isBoolLayer_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolLayer_878 ~v0 = du_isBoolLayer_878
du_isBoolLayer_878 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolLayer_878
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isBoolLayer_1014
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isBoolList
d_isBoolList_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isBoolList_880 ~v0 = du_isBoolList_880
du_isBoolList_880 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isBoolList_880
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isBoolList_1016
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isIdf
d_isIdf_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isIdf_882 ~v0 = du_isIdf_882
du_isIdf_882 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isIdf_882
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isIdf_1010
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isInt
d_isInt_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isInt_884 ~v0 = du_isInt_884
du_isInt_884 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isInt_884
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isInt_864
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isKone
d_isKone_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isKone_886 ~v0 = du_isKone_886
du_isKone_886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isKone_886
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isKone_1008
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isNat
d_isNat_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_isNat_888 ~v0 = du_isNat_888
du_isNat_888 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_isNat_888
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isNat_1116
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isOne
d_isOne_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_isOne_890 ~v0 = du_isOne_890
du_isOne_890 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_isOne_890
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isOne_1030
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isTag
d_isTag_892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isTag_892 ~v0 = du_isTag_892
du_isTag_892 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isTag_892
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTag_1040
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.isTail
d_isTail_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_isTail_894 ~v0 = du_isTail_894
du_isTail_894 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_isTail_894
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTail_876
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.litOnly
d_litOnly_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litOnly_898 ~v0 = du_litOnly_898
du_litOnly_898 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_litOnly_898
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_litOnly_1138
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.mk
d_mk_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_mk_904 ~v0 = du_mk_904
du_mk_904 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_mk_904
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_mk_922
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.monoidFold?
d_monoidFold'63'_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_monoidFold'63'_906 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.natFold?
d_natFold'63'_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_natFold'63'_910 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_natFold'63'_1160
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.natNF
d_natNF_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_natNF_912 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_natNF_1128
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.nilNF
d_nilNF_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilNF_916 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_nilNF_942
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.opFold?
d_opFold'63'_924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_opFold'63'_924 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_opFold'63'_998
      (coe v0)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.readAt
d_readAt_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_readAt_926 ~v0 = du_readAt_926
du_readAt_926 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_readAt_926
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_readAt_972
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.sideOf
d_sideOf_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sideOf_930 ~v0 = du_sideOf_930
du_sideOf_930 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sideOf_930
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_sideOf_886
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.tagOf
d_tagOf_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
d_tagOf_932 ~v0 = du_tagOf_932
du_tagOf_932 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
du_tagOf_932
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_tagOf_1046
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.tagSV
d_tagSV_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_tagSV_934 ~v0 = du_tagSV_934
du_tagSV_934 ::
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_tagSV_934
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_tagSV_1038
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.whenB
d_whenB_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_whenB_940 ~v0 = du_whenB_940
du_whenB_940 :: () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_whenB_940 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_whenB_880 v1
      v2
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.zeroOf
d_zeroOf_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
d_zeroOf_944 ~v0 = du_zeroOf_944
du_zeroOf_944 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Maybe Bool
du_zeroOf_944
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_zeroOf_1050
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST
d_LIST_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_974 ~v0 v1 = du_LIST_974 v1
du_LIST_974 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_974 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.GenAt
d_GenAt_978 a0 a1 a2 = ()
data T_GenAt_978 = C_at'45'head_980 | C_at'45'lit_986
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.genSV
d_genSV_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_genSV_988 ~v0 v1 = du_genSV_988 v1
du_genSV_988 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_genSV_988 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
             (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v1
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.opArg
d_opArg_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_opArg_992 ~v0 v1 v2 = du_opArg_992 v1 v2
du_opArg_992 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_opArg_992 v0 v1
  = if coe v1
      then coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
             (coe du_genSV_988 (coe v0))
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                (coe (1 :: Integer)))
      else coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                (coe (1 :: Integer)))
             (coe du_genSV_988 (coe v0))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.MonoidAlg
d_MonoidAlg_1016 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
newtype T_MonoidAlg_1016 = C_constructor_1052 T_GenAt_978
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.MonoidAlg.nilS
d_nilS_1044 ::
  T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1044 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.MonoidAlg.consS
d_consS_1046 ::
  T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consS_1046 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.MonoidAlg.addS
d_addS_1048 ::
  T_MonoidAlg_1016 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addS_1048 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.MonoidAlg.genS
d_genS_1050 :: T_MonoidAlg_1016 -> T_GenAt_978
d_genS_1050 v0
  = case coe v0 of
      C_constructor_1052 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.BLIST
d_BLIST_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_BLIST_1054 ~v0 = du_BLIST_1054
du_BLIST_1054 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_BLIST_1054
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.BOOL
d_BOOL_1056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_BOOL_1056 ~v0 = du_BOOL_1056
du_BOOL_1056 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_BOOL_1056
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.CaseAlg
d_CaseAlg_1070 a0 a1 a2 a3 a4 a5 a6 = ()
data T_CaseAlg_1070 = C_constructor_1096
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.CaseAlg.nilS
d_nilS_1090 ::
  T_CaseAlg_1070 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1090 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.CaseAlg.zeroS
d_zeroS_1092 ::
  T_CaseAlg_1070 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zeroS_1092 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.CaseAlg.unitS
d_unitS_1094 ::
  T_CaseAlg_1070 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_unitS_1094 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.NAT
d_NAT_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_NAT_1098 ~v0 = du_NAT_1098
du_NAT_1098 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_NAT_1098
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.NatAlg
d_NatAlg_1116 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_NatAlg_1116 = C_constructor_1146
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.NatAlg.nilS
d_nilS_1140 ::
  T_NatAlg_1116 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1140 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.NatAlg.consS
d_consS_1142 ::
  T_NatAlg_1116 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consS_1142 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.NatAlg.addS
d_addS_1144 ::
  T_NatAlg_1116 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addS_1144 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.MonoidInv
d_MonoidInv_1158 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_MonoidInv_1158
  = C_monoid'45'inv_1178 T_MonoidAlg_1016 | C_monoid'45'case_1186 |
    C_monoid'45'nat_1198
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.NatInv
d_NatInv_1210 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_NatInv_1210 = C_nat'45'inv_1228
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.whenB-inv
d_whenB'45'inv_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  Bool ->
  Maybe AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_whenB'45'inv_1238 ~v0 ~v1 v2 ~v3 ~v4 v5
  = du_whenB'45'inv_1238 v2 v5
du_whenB'45'inv_1238 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_whenB'45'inv_1238 v0 v1
  = coe
      seq (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v1))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.∧-inv
d_'8743''45'inv_1246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_'8743''45'inv_1246 ~v0 v1 ~v2 v3 = du_'8743''45'inv_1246 v1 v3
du_'8743''45'inv_1246 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_'8743''45'inv_1246 v0 v1
  = coe
      seq (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v1))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.m2-inv
d_m2'45'inv_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_m2'45'inv_1268 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8
  = du_m2'45'inv_1268 v5 v6
du_m2'45'inv_1268 ::
  Maybe AgdaAny ->
  Maybe AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_m2'45'inv_1268 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.bind-inv
d_bind'45'inv_1290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  Maybe AgdaAny ->
  (AgdaAny -> Maybe AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bind'45'inv_1290 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6
  = du_bind'45'inv_1290 v3 v6
du_bind'45'inv_1290 ::
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bind'45'inv_1290 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.headBase-inv
d_headBase'45'inv_1300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_headBase'45'inv_1300 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isInt-true
d_isInt'45'true_1392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isInt'45'true_1392 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.headOK-inv
d_headOK'45'inv_1424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_GenAt_978
d_headOK'45'inv_1424 ~v0 v1 v2 ~v3 = du_headOK'45'inv_1424 v1 v2
du_headOK'45'inv_1424 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  T_GenAt_978
du_headOK'45'inv_1424 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'head_18
               -> coe C_at'45'head_980
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v2
               -> coe C_at'45'lit_986
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
        -> coe seq (coe v1) (coe C_at'45'lit_986)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.constOf-inv
d_constOf'45'inv_1440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_constOf'45'inv_1440 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.genOf-inv
d_genOf'45'inv_1464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_genOf'45'inv_1464 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isTail-inv
d_isTail'45'inv_1486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isTail'45'inv_1486 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.sideOf-inv
d_sideOf'45'inv_1518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sideOf'45'inv_1518 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6
  = du_sideOf'45'inv_1518 v3 v4
du_sideOf'45'inv_1518 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sideOf'45'inv_1518 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             seq (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.first
d_first_1546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_first_1546 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.second
d_second_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_second_1572 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.orElse-inv
d_orElse'45'inv_1598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  Maybe AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_orElse'45'inv_1598 ~v0 ~v1 v2 ~v3 ~v4 v5
  = du_orElse'45'inv_1598 v2 v5
du_orElse'45'inv_1598 ::
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_orElse'45'inv_1598 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.side-inv
d_side'45'inv_1620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_side'45'inv_1620 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.consOf-inv
d_consOf'45'inv_1644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_consOf'45'inv_1644 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.inTable-inv
d_inTable'45'inv_1708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inTable'45'inv_1708 ~v0 v1 v2 v3 ~v4 ~v5 ~v6
  = du_inTable'45'inv_1708 v1 v2 v3
du_inTable'45'inv_1708 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inTable'45'inv_1708 v0 v1 v2
  = let v3
          = coe
              du_whenB'45'inv_1238
              (coe
                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v1))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_headOK_866
                    (coe v0) (coe v2)))
              erased in
    coe
      (coe
         seq (coe v3)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                  (coe
                     du_'8743''45'inv_1246
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v1))
                     erased))
               (coe du_headOK'45'inv_1424 (coe v0) (coe v2)))))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.read-inv
d_read'45'inv_1740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_MonoidInv_1158
d_read'45'inv_1740 v0 v1 v2 ~v3 v4 ~v5 v6 v7 ~v8 ~v9 ~v10 ~v11
  = du_read'45'inv_1740 v0 v1 v2 v4 v6 v7
du_read'45'inv_1740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  T_MonoidInv_1158
du_read'45'inv_1740 v0 v1 v2 v3 v4 v5
  = let v6
          = coe
              du_m2'45'inv_1268
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_constOf_868
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_nilNF_942
                    (coe v0) (coe v1) (coe v2)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v3) (coe du_LIST_974 (coe v5)) (coe v4)))
              (coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_consOf_904
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_consNF_954
                       (coe v0) (coe v1) (coe v2)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                          (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                       (coe v3) (coe du_LIST_974 (coe v5)) (coe v4)))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_inTable_912
                    (coe v5))) in
    coe
      (case coe v6 of
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
           -> case coe v8 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                  -> case coe v10 of
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                         -> coe
                              seq (coe v12)
                              (let v13
                                     = coe
                                         du_bind'45'inv_1290
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_consOf_904
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_consNF_954
                                               (coe v0) (coe v1) (coe v2)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                               (coe v3) (coe du_LIST_974 (coe v5)) (coe v4)))
                                         erased in
                               coe
                                 (case coe v13 of
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
                                      -> case coe v14 of
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v16 v17
                                             -> case coe v17 of
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v18 v19
                                                    -> coe
                                                         seq (coe v15)
                                                         (let v20
                                                                = coe
                                                                    du_inTable'45'inv_1708 (coe v5)
                                                                    (coe v16) (coe v18) in
                                                          coe
                                                            (case coe v20 of
                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v21 v22
                                                                 -> case coe v22 of
                                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v23 v24
                                                                        -> coe
                                                                             C_monoid'45'inv_1178
                                                                             (coe
                                                                                C_constructor_1052
                                                                                v24)
                                                                      _ -> MAlonzo.RTE.mazUnreachableError
                                                               _ -> MAlonzo.RTE.mazUnreachableError))
                                                  _ -> MAlonzo.RTE.mazUnreachableError
                                           _ -> MAlonzo.RTE.mazUnreachableError
                                    _ -> MAlonzo.RTE.mazUnreachableError))
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.opFold-inv
d_opFold'45'inv_1794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_MonoidInv_1158
d_opFold'45'inv_1794 v0 v1 v2 ~v3 v4 v5 v6 ~v7 ~v8
  = du_opFold'45'inv_1794 v0 v1 v2 v4 v5 v6
du_opFold'45'inv_1794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_MonoidInv_1158
du_opFold'45'inv_1794 v0 v1 v2 v3 v4 v5
  = coe
      du_go_1814 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_headBase_860
         (coe v4))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.go
d_go_1814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_MonoidInv_1158
d_go_1814 v0 v1 v2 ~v3 v4 ~v5 v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
  = du_go_1814 v0 v1 v2 v4 v6 v9
du_go_1814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  T_MonoidInv_1158
du_go_1814 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_read'45'inv_1740 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.CaseInv
d_CaseInv_1838 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_CaseInv_1838 = C_case'45'inv_1852
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isKone-inv
d_isKone'45'inv_1856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isKone'45'inv_1856 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isIdf-inv
d_isIdf'45'inv_1874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isIdf'45'inv_1874 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isBoolF-inv
d_isBoolF'45'inv_1892 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isBoolF'45'inv_1892 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isBoolLayer-inv
d_isBoolLayer'45'inv_1910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isBoolLayer'45'inv_1910 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isBoolList-inv
d_isBoolList'45'inv_1928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isBoolList'45'inv_1928 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isOne-inv
d_isOne'45'inv_1946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isOne'45'inv_1946 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isBool-inv
d_isBool'45'inv_1978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isBool'45'inv_1978 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isTag-inv
d_isTag'45'inv_2012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isTag'45'inv_2012 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.tagOf-inv
d_tagOf'45'inv_2080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tagOf'45'inv_2080 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.zeroOf-inv
d_zeroOf'45'inv_2106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_zeroOf'45'inv_2106 ~v0 v1 v2 ~v3 ~v4
  = du_zeroOf'45'inv_2106 v1 v2
du_zeroOf'45'inv_2106 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_zeroOf'45'inv_2106 v0 v1
  = let v2
          = coe
              du_orElse'45'inv_1598
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_whenB_880
                 (coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTag_1040
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0))
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTail_876
                       (coe v1)))
                 (coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)))
              erased in
    coe
      (case coe v2 of
         MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
           -> let v4
                    = coe
                        du_whenB'45'inv_1238
                        (coe
                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTag_1040
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v0))
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTail_876
                              (coe v1)))
                        erased in
              coe
                (coe
                   seq (coe v4)
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
         MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
           -> let v4
                    = coe
                        du_whenB'45'inv_1238
                        (coe
                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTail_876
                              (coe v0))
                           (coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isTag_1040
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v1)))
                        erased in
              coe
                (coe
                   seq (coe v4)
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.armAt
d_armAt_2142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_armAt_2142 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.armNot
d_armNot_2170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_armNot_2170 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.arms-inv
d_arms'45'inv_2194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_arms'45'inv_2194 ~v0 v1 v2 v3 ~v4 = du_arms'45'inv_2194 v1 v2 v3
du_arms'45'inv_2194 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_arms'45'inv_2194 v0 v1 v2
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe
            seq (coe v2)
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.caseOf-inv
d_caseOf'45'inv_2224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CaseAlg_1070
d_caseOf'45'inv_2224 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.caseFold-inv
d_caseFold'45'inv_2274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CaseInv_1838
d_caseFold'45'inv_2274 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9
  = du_caseFold'45'inv_2274 v3 v5
du_caseFold'45'inv_2274 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_CaseInv_1838
du_caseFold'45'inv_2274 v0 v1
  = let v2
          = coe
              du_whenB'45'inv_1238
              (coe
                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isBoolList_1016
                    (coe v1))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isBool_1032
                    (coe v0)))
              erased in
    coe (coe seq (coe v2) (coe du_go_2294))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.go
d_go_2294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_CaseInv_1838
d_go_2294 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14
  = du_go_2294
du_go_2294 :: T_CaseInv_1838
du_go_2294 = coe C_case'45'inv_1852
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.isNat-inv
d_isNat'45'inv_2306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_isNat'45'inv_2306 = erased
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.litOnly-inv
d_litOnly'45'inv_2364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_litOnly'45'inv_2364 ~v0 v1 v2 ~v3 ~v4 ~v5
  = du_litOnly'45'inv_2364 v1 v2
du_litOnly'45'inv_2364 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_litOnly'45'inv_2364 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v2
        -> let v3
                 = coe
                     du_whenB'45'inv_1238
                     (coe
                        MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v0))
                     erased in
           coe
             (case coe v3 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v4)))
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.natRead-inv
d_natRead'45'inv_2392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NatInv_1210
d_natRead'45'inv_2392 v0 v1 v2 v3 v4 ~v5 ~v6
  = du_natRead'45'inv_2392 v0 v1 v2 v3 v4
du_natRead'45'inv_2392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_NatInv_1210
du_natRead'45'inv_2392 v0 v1 v2 v3 v4
  = let v5
          = coe
              du_m2'45'inv_1268
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_constOf_868
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_nilNF_942
                    (coe v0) (coe v1) (coe v2)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                       (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                    (coe v3) (coe du_NAT_1098) (coe v4)))
              (coe
                 MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_consOf_904
                    (coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_natNF_1128
                       (coe v0) (coe v1) (coe v2)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                          (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                       (coe v3) (coe du_NAT_1098) (coe v4)))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_litOnly_1138)) in
    coe
      (case coe v5 of
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
           -> case coe v7 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                  -> case coe v9 of
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                         -> coe
                              seq (coe v11)
                              (let v12
                                     = coe
                                         du_bind'45'inv_1290
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_consOf_904
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_natNF_1128
                                               (coe v0) (coe v1) (coe v2)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                               (coe v3) (coe du_NAT_1098) (coe v4)))
                                         erased in
                               coe
                                 (case coe v12 of
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                                      -> case coe v13 of
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
                                             -> case coe v16 of
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
                                                    -> coe
                                                         seq (coe v14)
                                                         (let v19
                                                                = coe
                                                                    du_litOnly'45'inv_2364 (coe v15)
                                                                    (coe v17) in
                                                          coe
                                                            (case coe v19 of
                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v20 v21
                                                                 -> case coe v21 of
                                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v22 v23
                                                                        -> coe
                                                                             seq (coe v23)
                                                                             (coe C_nat'45'inv_1228)
                                                                      _ -> MAlonzo.RTE.mazUnreachableError
                                                               _ -> MAlonzo.RTE.mazUnreachableError))
                                                  _ -> MAlonzo.RTE.mazUnreachableError
                                           _ -> MAlonzo.RTE.mazUnreachableError
                                    _ -> MAlonzo.RTE.mazUnreachableError))
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.natFold-inv
d_natFold'45'inv_2442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NatInv_1210
d_natFold'45'inv_2442 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8
  = du_natFold'45'inv_2442 v0 v1 v2 v3 v4 v5 v6
du_natFold'45'inv_2442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_NatInv_1210
du_natFold'45'inv_2442 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              du_whenB'45'inv_1238
              (coe
                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isNat_1116
                    (coe v5))
                 (coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.du_isInt_864
                    (coe v3)))
              erased in
    coe
      (coe
         seq (coe v7)
         (coe du_go_2460 (coe v0) (coe v1) (coe v2) (coe v4) (coe v6)))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.go
d_go_2460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NatInv_1210
d_go_2460 v0 v1 v2 ~v3 v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_go_2460 v0 v1 v2 v4 v6
du_go_2460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_NatInv_1210
du_go_2460 v0 v1 v2 v3 v4
  = coe
      du_natRead'45'inv_2392 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion.monoidFold-inv
d_monoidFold'45'inv_2484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_MonoidInv_1158
d_monoidFold'45'inv_2484 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8
  = du_monoidFold'45'inv_2484 v0 v1 v2 v3 v4 v5 v6
du_monoidFold'45'inv_2484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> T_MonoidInv_1158
du_monoidFold'45'inv_2484 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_go_2538 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_opFold'63'_998
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6))
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.goC
d_goC_2502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_MonoidInv_1158
d_goC_2502 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
  = du_goC_2502 v3 v5 v9
du_goC_2502 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_MonoidInv_1158
du_goC_2502 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             seq (coe v3)
             (let v4 = coe du_caseFold'45'inv_2274 (coe v0) (coe v1) in
              coe (coe seq (coe v4) (coe C_monoid'45'case_1186)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.goN
d_goN_2520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_MonoidInv_1158
d_goN_2520 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
  = du_goN_2520 v0 v1 v2 v3 v4 v5 v6 v9
du_goN_2520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  T_MonoidInv_1158
du_goN_2520 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> let v9
                 = coe
                     du_natFold'45'inv_2442 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v5) (coe v6) in
           coe (coe seq (coe v9) (coe C_monoid'45'nat_1198))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_goC_2502 (coe v3) (coe v5)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_caseFold'63'_1100
                (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.MonoidInversion._.go
d_go_2538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_MonoidInv_1158
d_go_2538 v0 v1 v2 v3 v4 v5 v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
  = du_go_2538 v0 v1 v2 v3 v4 v5 v6 v9
du_go_2538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  T_MonoidInv_1158
du_go_2538 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             du_opFold'45'inv_1794 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
             (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_goN_2520 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_natFold'63'_1160
                (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
