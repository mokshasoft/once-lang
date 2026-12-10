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

module MAlonzo.Code.Once.LinCore.Core.Show where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Integer.Show
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Core.Show._._∋[_]_
d__'8715''91'_'93'__12 a0 a1 a2 a3 = ()
-- Once.LinCore.Core.Show._.Body
d_Body_34 a0 a1 a2 = ()
-- Once.LinCore.Core.Show._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.Core.Show._.LF
d_LF_70 a0 = ()
-- Once.LinCore.Core.Show._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.Core.Show._.Sig
d_Sig_102 a0 = ()
-- Once.LinCore.Core.Show._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Core.Show._.Sig.info
d_info_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Core.Show._.Sig.sA
d_sA_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Core.Show._.Sig.sB
d_sB_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Core.Show._.SV
d_SV_766 a0 = ()
-- Once.LinCore.Core.Show.showℕ
d_showℕ_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showℕ_804 ~v0 = du_showℕ_804
du_showℕ_804 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showℕ_804 = coe MAlonzo.Code.Data.Nat.Show.d_show_56
-- Once.LinCore.Core.Show.nameS
d_nameS_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameS_806 ~v0 v1 = du_nameS_806 v1
du_nameS_806 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nameS_806 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10 (coe v0))
-- Once.LinCore.Core.Show.sigS
d_sigS_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_sigS_810 ~v0 v1 = du_sigS_810 v1
du_sigS_810 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_sigS_810 v0
  = coe
      du_nameS_806
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_name_116
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.Core.Show.labS
d_labS_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_labS_820 ~v0 ~v1 v2 ~v3 ~v4 = du_labS_820 v2
du_labS_820 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_labS_820 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("L" :: Data.Text.Text) (coe du_showℕ_804 v0)
-- Once.LinCore.Core.Show.p1
d_p1_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_p1_824 ~v0 v1 v2 = du_p1_824 v1 v2
du_p1_824 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_p1_824 v0 v1
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("(" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20 v0
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (" " :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1
               (")" :: Data.Text.Text))))
-- Once.LinCore.Core.Show.p2
d_p2_830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_p2_830 ~v0 v1 v2 v3 = du_p2_830 v1 v2 v3
du_p2_830 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_p2_830 v0 v1 v2
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("(" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20 v0
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (" " :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (" " :: Data.Text.Text)
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20 v2
                     (")" :: Data.Text.Text))))))
-- Once.LinCore.Core.Show.showSV
d_showSV_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showSV_838 ~v0 v1 = du_showSV_838 v1
du_showSV_838 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showSV_838 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'unit_1332
        -> coe ("()" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'pair_1334 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("<" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showSV_838 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("," :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_showSV_838 (coe v2)) (">" :: Data.Text.Text))))
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'inl_1336 v1
        -> coe
             du_p1_824 (coe ("inl" :: Data.Text.Text))
             (coe du_showSV_838 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'inr_1338 v1
        -> coe
             du_p1_824 (coe ("inr" :: Data.Text.Text))
             (coe du_showSV_838 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'var_1340 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("v" :: Data.Text.Text) (coe du_showℕ_804 v1)
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'int_1342 v1
        -> coe MAlonzo.Code.Data.Integer.Show.d_show_6 (coe v1)
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'op_1344 v1 v2
        -> coe
             du_p1_824
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_sigS_810 (coe v1))
                (coe
                   du_addTag_860
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1544 (coe v1))))
             (coe du_showSV_838 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show._.addTag
d_addTag_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_addTag_860 ~v0 ~v1 ~v2 v3 = du_addTag_860 v3
du_addTag_860 ::
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_addTag_860 v0
  = if coe v0
      then coe ("{+}" :: Data.Text.Text)
      else coe ("{not +}" :: Data.Text.Text)
-- Once.LinCore.Core.Show.showMSV
d_showMSV_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showMSV_862 ~v0 v1 = du_showMSV_862 v1
du_showMSV_862 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_SV_1330 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showMSV_862 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe du_showSV_838 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe ("?" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.carrierS
d_carrierS_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_carrierS_866 ~v0 v1 = du_carrierS_866 v1
du_carrierS_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_carrierS_866 v0
  = let v1 = "other" :: Data.Text.Text in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe ("1" :: Data.Text.Text)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> coe
                du_p2_830 (coe ("*" :: Data.Text.Text))
                (coe du_carrierS_866 (coe v2)) (coe du_carrierS_866 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
           -> coe
                du_p2_830 (coe ("+" :: Data.Text.Text))
                (coe du_carrierS_866 (coe v2)) (coe du_carrierS_866 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> coe ("Int" :: Data.Text.Text)
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                  -> coe ("Float" :: Data.Text.Text)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v1)
-- Once.LinCore.Core.Show.showLF
d_showLF_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showLF_876 ~v0 v1 = du_showLF_876 v1
du_showLF_876 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showLF_876 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe ("Id" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe ("1" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe ("0" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v1
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
               -> coe ("Int" :: Data.Text.Text)
             MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
               -> coe ("Float" :: Data.Text.Text)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v1
        -> coe
             du_p1_824 (coe ("\956" :: Data.Text.Text))
             (coe du_showLF_876 (coe v1))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v1 v2
        -> coe
             du_p2_830 (coe ("+" :: Data.Text.Text))
             (coe du_showLF_876 (coe v1)) (coe du_showLF_876 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             du_p2_830 (coe ("*" :: Data.Text.Text))
             (coe du_showLF_876 (coe v1)) (coe du_showLF_876 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.showTm
d_showTm_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showTm_896 ~v0 ~v1 v2 v3 v4 v5 = du_showTm_896 v2 v3 v4 v5
du_showTm_896 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showTm_896 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
        -> coe ("id" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
        -> coe
             du_p2_830 (coe ("\8728" :: Data.Text.Text))
             (coe du_showTm_896 (coe v0) (coe v5) (coe v2) (coe v8))
             (coe du_showTm_896 (coe v0) (coe v1) (coe v5) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                      -> coe
                           du_p2_830 (coe ("\8855" :: Data.Text.Text))
                           (coe du_showTm_896 (coe v0) (coe v11) (coe v13) (coe v9))
                           (coe du_showTm_896 (coe v0) (coe v12) (coe v14) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
        -> coe ("\961" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
        -> coe ("\961\8315" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
        -> coe ("\955u" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
        -> coe ("\955u\8315" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
        -> coe ("assoc" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
        -> coe ("assoc\8315" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
        -> coe ("swap" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
        -> coe ("dup" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
        -> coe ("drop" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
        -> coe ("inl" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
        -> coe ("inr" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v8 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
               -> coe
                    du_p2_830 (coe ("case" :: Data.Text.Text))
                    (coe du_showTm_896 (coe v0) (coe v10) (coe v2) (coe v8))
                    (coe du_showTm_896 (coe v0) (coe v11) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964
        -> coe ("zero" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
        -> coe ("dist" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
        -> coe ("In" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986
        -> coe ("Out" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v4 v6 v9 v10 v11
        -> case coe v10 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("(cata@" :: Data.Text.Text)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (MAlonzo.Code.Once.SourcePath.d_showPath_84 (coe v9))
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (" " :: Data.Text.Text)
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (coe du_showLF_876 (coe v4))
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (" \8594" :: Data.Text.Text)
                                (coe
                                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                   (coe du_carrierS_866 (coe v2))
                                   (coe
                                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                      (" [nil: " :: Data.Text.Text)
                                      (coe
                                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                         (coe
                                            du_showMSV_862
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_sev_1370
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794
                                                  (coe v4) (coe v0) (coe v10))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                     (coe v4) (coe v10))
                                                  (coe v2))
                                               (coe v2) (coe v11)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_envOf_1346
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'inl_1336
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'unit_1332))))
                                         (coe
                                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                            (" cons: " :: Data.Text.Text)
                                            (coe
                                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                               (coe
                                                  du_showMSV_862
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_sev_1370
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794
                                                        (coe v4) (coe v0) (coe v10))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                           (coe v4) (coe v10))
                                                        (coe v2))
                                                     (coe v2) (coe v11)
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_envOf_1346
                                                        (coe v0))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'inr_1338
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'pair_1334
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'var_1340
                                                              (coe (0 :: Integer)))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_sv'45'var_1340
                                                              (coe (1 :: Integer)))))))
                                               (coe
                                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                  ("] " :: Data.Text.Text)
                                                  (coe
                                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                     (coe
                                                        du_showTm_896
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794
                                                           (coe v4) (coe v0) (coe v10))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                              (coe v4) (coe v10))
                                                           (coe v2))
                                                        (coe v2) (coe v11))
                                                     (")" :: Data.Text.Text))))))))))))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
               -> coe
                    du_p1_824
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       ("bcata@" :: Data.Text.Text)
                       (MAlonzo.Code.Once.SourcePath.d_showPath_84 (coe v9)))
                    (coe
                       du_showTm_896
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v4) (coe v6)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v4)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                          (coe v2))
                       (coe v2) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v4 v5 v6 v7 v8 v9 v10 v12
        -> coe
             du_p1_824 (coe ("clo" :: Data.Text.Text))
             (coe du_labS_820 (coe v5))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v5 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v13 v14
                      -> coe
                           du_p1_824 (coe ("app" :: Data.Text.Text))
                           (coe du_labS_820 (coe v13))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                      -> coe
                           du_p1_824 (coe ("lend" :: Data.Text.Text))
                           (coe
                              du_showTm_896
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v9))
                              (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
        -> coe
             du_p1_824 (coe ("blift" :: Data.Text.Text))
             (coe
                du_showTm_896 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                (coe v1) (coe v2) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> coe
                    du_p1_824 (coe ("bfst" :: Data.Text.Text))
                    (coe du_showTm_896 (coe v9) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> coe
                    du_p1_824 (coe ("bsnd" :: Data.Text.Text))
                    (coe du_showTm_896 (coe v10) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v10 v11
               -> coe
                    du_p2_830 (coe ("bcaseE" :: Data.Text.Text))
                    (coe du_showTm_896 (coe v10) (coe v1) (coe v2) (coe v8))
                    (coe du_showTm_896 (coe v11) (coe v1) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v8
               -> coe
                    du_p1_824 (coe ("bout" :: Data.Text.Text))
                    (coe
                       du_showTm_896
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v8)
                          (coe v0))
                       (coe v1) (coe v2) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
        -> coe ("bcopy" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v5 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v10 v11
               -> coe
                    du_p1_824 (coe ("bapp" :: Data.Text.Text))
                    (coe du_labS_820 (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
               -> coe
                    du_p1_824 (coe ("lam" :: Data.Text.Text))
                    (coe
                       du_showTm_896 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                          (coe v13))
                       (coe v14) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
               -> coe
                    du_p1_824 (coe ("lam\969" :: Data.Text.Text))
                    (coe du_showTm_896 (coe v1) (coe v13) (coe v14) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144
        -> coe ("ev" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
        -> coe ("bev" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v11 v12 v13 v14
               -> coe
                    du_p1_824 (coe ("lam\969\7580" :: Data.Text.Text))
                    (coe
                       du_showTm_896 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v1)
                          (coe v13))
                       (coe v14) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
        -> coe ("ev\969" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184
        -> coe ("unf" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
        -> coe ("out" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v6
        -> coe ("const" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v4
        -> coe
             du_p1_824 (coe ("op" :: Data.Text.Text)) (coe du_sigS_810 (coe v4))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v7 v8
        -> coe
             du_p1_824 (coe ("iter" :: Data.Text.Text))
             (coe
                du_showTm_896 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                   (coe v1))
                (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.showBody
d_showBody_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showBody_964 ~v0 ~v1 v2 v3 = du_showBody_964 v2 v3
du_showBody_964 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2528 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showBody_964 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2542 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v8 v9 v10 v11 v12
               -> coe
                    du_p1_824 (coe ("once" :: Data.Text.Text))
                    (coe
                       du_showTm_896 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v10)
                          (coe v11))
                       (coe v12) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2554 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v8 v9 v10 v11 v12
               -> coe
                    du_p1_824 (coe ("many" :: Data.Text.Text))
                    (coe du_showTm_896 (coe v10) (coe v11) (coe v12) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.showDefs
d_showDefs_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showDefs_972 ~v0 v1 v2 = du_showDefs_972 v1 v2
du_showDefs_972 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showDefs_972 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2558
        -> coe ("" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2564 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v6 v7
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    (coe du_showDefs_972 (coe v6) (coe v4))
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       ("L" :: Data.Text.Text)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (coe
                             du_showℕ_804
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_len_736 (coe v6)))
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (" = " :: Data.Text.Text)
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (coe du_showBody_964 (coe v7) (coe v5))
                                ("\n" :: Data.Text.Text)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
