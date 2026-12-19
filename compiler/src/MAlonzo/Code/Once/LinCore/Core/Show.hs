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
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Integer.Show
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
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
d_info_684 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_684 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Core.Show._.Sig.sA
d_sA_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Core.Show._.Sig.sB
d_sB_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Core.Show._.SV
d_SV_776 a0 = ()
-- Once.LinCore.Core.Show.showℕ
d_showℕ_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showℕ_850 ~v0 = du_showℕ_850
du_showℕ_850 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showℕ_850 = coe MAlonzo.Code.Data.Nat.Show.d_show_56
-- Once.LinCore.Core.Show.nameS
d_nameS_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameS_852 ~v0 v1 = du_nameS_852 v1
du_nameS_852 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nameS_852 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10 (coe v0))
-- Once.LinCore.Core.Show.sigS
d_sigS_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_sigS_856 ~v0 v1 = du_sigS_856 v1
du_sigS_856 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_sigS_856 v0
  = coe
      du_nameS_852
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_name_116
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))
-- Once.LinCore.Core.Show.labS
d_labS_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_labS_866 ~v0 ~v1 v2 ~v3 ~v4 = du_labS_866 v2
du_labS_866 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_labS_866 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("L" :: Data.Text.Text) (coe du_showℕ_850 v0)
-- Once.LinCore.Core.Show.p1
d_p1_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_p1_870 ~v0 v1 v2 = du_p1_870 v1 v2
du_p1_870 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_p1_870 v0 v1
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
d_p2_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_p2_876 ~v0 v1 v2 v3 = du_p2_876 v1 v2 v3
du_p2_876 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_p2_876 v0 v1 v2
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
d_showSV_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showSV_884 ~v0 v1 = du_showSV_884 v1
du_showSV_884 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showSV_884 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
        -> coe ("()" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("<" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showSV_884 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("," :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_showSV_884 (coe v2)) (">" :: Data.Text.Text))))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v1
        -> coe
             du_p1_870 (coe ("inl" :: Data.Text.Text))
             (coe du_showSV_884 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v1
        -> coe
             du_p1_870 (coe ("inr" :: Data.Text.Text))
             (coe du_showSV_884 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("v" :: Data.Text.Text) (coe du_showℕ_850 v1)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'hidden_786
        -> coe ("?" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
               -> coe MAlonzo.Code.Data.Integer.Show.d_show_6 (coe v2)
             MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
               -> coe ("float" :: Data.Text.Text)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v1 v2
        -> coe
             du_p1_870
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_sigS_856 (coe v1))
                (coe
                   du_addTag_928
                   (coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAdd_1536 (coe v1))))
             (coe du_showSV_884 (coe v2))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lam1_802 v1 v2 v3 v4 v5 v6 v7
        -> coe
             du_p1_870 (coe ("lam" :: Data.Text.Text))
             (coe du_showSV_884 (coe v7))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω_812 v1 v2 v3 v4 v5 v6 v7
        -> coe
             du_p1_870 (coe ("lam\969" :: Data.Text.Text))
             (coe du_showSV_884 (coe v7))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω'7580'_822 v1 v2 v3 v4 v5 v6 v7
        -> coe
             du_p1_870 (coe ("lam\969\7580" :: Data.Text.Text))
             (coe du_showSV_884 (coe v7))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'ct_824 v1
        -> coe
             du_p1_870 (coe ("clo" :: Data.Text.Text))
             (coe du_showSV_884 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v1
        -> coe
             du_p1_870 (coe ("in" :: Data.Text.Text))
             (coe du_showSV_884 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v1 v2 v3
        -> coe
             du_p1_870 (coe ("cond" :: Data.Text.Text))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showSV_884 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" ? " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_showSV_884 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" : " :: Data.Text.Text) (coe du_showSV_884 (coe v3))))))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'app_830 v1 v2
        -> coe
             du_p1_870
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                ("v" :: Data.Text.Text) (coe du_showℕ_850 v1))
             (coe du_showSV_884 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show._.addTag
d_addTag_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_addTag_928 ~v0 ~v1 ~v2 v3 = du_addTag_928 v3
du_addTag_928 ::
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_addTag_928 v0
  = if coe v0
      then coe ("{+}" :: Data.Text.Text)
      else coe ("{not +}" :: Data.Text.Text)
-- Once.LinCore.Core.Show.showNF
d_showNF_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showNF_930 ~v0 v1 = du_showNF_930 v1
du_showNF_930 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showNF_930 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    (coe du_showSV_884 (coe v3))
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (" (" :: Data.Text.Text)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (coe
                             du_showℕ_850
                             (coe
                                MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                                (coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618) v2))
                          (" steps)" :: Data.Text.Text)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe ("?" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.carrierS
d_carrierS_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_carrierS_936 ~v0 v1 = du_carrierS_936 v1
du_carrierS_936 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_carrierS_936 v0
  = let v1 = "other" :: Data.Text.Text in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
           -> coe ("1" :: Data.Text.Text)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v2 v3
           -> coe
                du_p2_876 (coe ("*" :: Data.Text.Text))
                (coe du_carrierS_936 (coe v2)) (coe du_carrierS_936 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v2 v3
           -> coe
                du_p2_876 (coe ("+" :: Data.Text.Text))
                (coe du_carrierS_936 (coe v2)) (coe du_carrierS_936 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                  -> coe ("Int" :: Data.Text.Text)
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                  -> coe ("Float" :: Data.Text.Text)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v1)
-- Once.LinCore.Core.Show.showLF
d_showLF_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showLF_946 ~v0 v1 = du_showLF_946 v1
du_showLF_946 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showLF_946 v0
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
             du_p1_870 (coe ("\956" :: Data.Text.Text))
             (coe du_showLF_946 (coe v1))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v1 v2
        -> coe
             du_p2_876 (coe ("+" :: Data.Text.Text))
             (coe du_showLF_946 (coe v1)) (coe du_showLF_946 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             du_p2_876 (coe ("*" :: Data.Text.Text))
             (coe du_showLF_946 (coe v1)) (coe du_showLF_946 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.showTm
d_showTm_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showTm_966 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
        -> coe ("id" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v8 v11 v12
        -> coe
             du_p2_876 (coe ("\8728" :: Data.Text.Text))
             (coe
                d_showTm_966 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4) (coe v5)
                (coe v11))
             (coe
                d_showTm_966 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8) (coe v5)
                (coe v12))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                      -> coe
                           du_p2_876 (coe ("\8855" :: Data.Text.Text))
                           (coe
                              d_showTm_966 (coe v0) (coe v1) (coe v2) (coe v14) (coe v16)
                              (coe v5) (coe v12))
                           (coe
                              d_showTm_966 (coe v0) (coe v1) (coe v2) (coe v15) (coe v17)
                              (coe v5) (coe v13))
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
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    du_p2_876 (coe ("case" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v2) (coe v13) (coe v4) (coe v5)
                       (coe v11))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v2) (coe v14) (coe v4) (coe v5)
                       (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964
        -> coe ("zero" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
        -> coe ("dist" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
        -> coe ("In" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986
        -> coe ("Out" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v7 v9 v12 v13 v14
        -> case coe v13 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("(cata@" :: Data.Text.Text)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (MAlonzo.Code.Once.SourcePath.d_showPath_84 (coe v12))
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (" " :: Data.Text.Text)
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (coe du_showLF_946 (coe v7))
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (" \8594" :: Data.Text.Text)
                                (coe
                                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                   (coe du_carrierS_936 (coe v4))
                                   (coe
                                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                      (" [nil: " :: Data.Text.Text)
                                      (coe
                                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                         (coe
                                            du_showNF_930
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_nf_998
                                               v0
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)
                                               v1
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794
                                                  (coe v7) (coe v2) (coe v13))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                     (coe v7) (coe v13))
                                                  (coe v4))
                                               v4 v5 v14
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                                  (coe v2))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)))
                                         (coe
                                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                            (" cons: " :: Data.Text.Text)
                                            (coe
                                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                               (coe
                                                  du_showNF_930
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.d_nf_998
                                                     v0
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)
                                                     v1
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794
                                                        (coe v7) (coe v2) (coe v13))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                           (coe v7) (coe v13))
                                                        (coe v4))
                                                     v4 v5 v14
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_envOf_868
                                                        (coe v2))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                                              (coe (0 :: Integer)))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                                                              (coe (1 :: Integer)))))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_cap_1618)))
                                               (coe
                                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                  ("] " :: Data.Text.Text)
                                                  (coe
                                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                     (d_showTm_966
                                                        (coe v0) (coe v1)
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794
                                                           (coe v7) (coe v2) (coe v13))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                              (coe v7) (coe v13))
                                                           (coe v4))
                                                        (coe v4) (coe v5) (coe v14))
                                                     (")" :: Data.Text.Text))))))))))))
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
               -> coe
                    du_p1_870
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       ("bcata@" :: Data.Text.Text)
                       (MAlonzo.Code.Once.SourcePath.d_showPath_84 (coe v12)))
                    (coe
                       d_showTm_966 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v7) (coe v9)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v7)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                          (coe v4))
                       (coe v4) (coe v5) (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v7 v8 v9 v10 v11 v12 v13 v15
        -> coe
             du_p1_870 (coe ("clo" :: Data.Text.Text))
             (coe du_labS_866 (coe v8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v8 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v14 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v16 v17
                      -> coe
                           du_p1_870 (coe ("app" :: Data.Text.Text))
                           (coe du_labS_866 (coe v16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> case coe v4 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                      -> coe
                           du_p1_870 (coe ("lend" :: Data.Text.Text))
                           (coe
                              d_showTm_966 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v2)
                                 (coe v12))
                              (coe v13) (coe v15) (coe v5) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v10
        -> coe
             du_p1_870 (coe ("blift" :: Data.Text.Text))
             (coe
                d_showTm_966 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)
                (coe v4) (coe v5) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    du_p1_870 (coe ("bfst" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v12) (coe v3) (coe v4) (coe v5)
                       (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v11
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> coe
                    du_p1_870 (coe ("bsnd" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5)
                       (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v11 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> coe
                    du_p2_876 (coe ("bcaseE" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v13) (coe v3) (coe v4) (coe v5)
                       (coe v11))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v14) (coe v3) (coe v4) (coe v5)
                       (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v11
               -> coe
                    du_p1_870 (coe ("bout" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v11)
                          (coe v2))
                       (coe v3) (coe v4) (coe v5) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
        -> coe ("bcopy" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v8 v12
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v13 v14
               -> coe
                    du_p1_870 (coe ("bapp" :: Data.Text.Text))
                    (coe du_labS_866 (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    du_p1_870 (coe ("lam" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v5) (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    du_p1_870 (coe ("lam\969" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v3) (coe v16) (coe v17)
                       (coe v5) (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144
        -> coe ("ev" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
        -> coe ("bev" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v12 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v14 v15 v16 v17
               -> coe
                    du_p1_870 (coe ("lam\969\7580" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v3)
                          (coe v16))
                       (coe v17) (coe v5) (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
        -> coe ("ev\969" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184
        -> coe ("unf" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
        -> coe ("out" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v9
        -> coe ("const" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v7
        -> coe
             du_p1_870 (coe ("op" :: Data.Text.Text)) (coe du_sigS_856 (coe v7))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v10 v11
        -> coe
             du_p1_870 (coe ("iter" :: Data.Text.Text))
             (coe
                d_showTm_966 (coe v0) (coe v1) (coe v2) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v4)
                   (coe v3))
                (coe v5) (coe v10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.showBody
d_showBody_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showBody_1118 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v11 v12 v13 v14 v15
               -> coe
                    du_p1_870 (coe ("once" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v13)
                          (coe v14))
                       (coe v15) (coe v3) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v11 v12 v13 v14 v15
               -> coe
                    du_p1_870 (coe ("many" :: Data.Text.Text))
                    (coe
                       d_showTm_966 (coe v0) (coe v1) (coe v13) (coe v14) (coe v15)
                       (coe v3) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Show.showDefs
d_showDefs_1130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showDefs_1130 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572
        -> coe ("" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v7 v8
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    (d_showDefs_1130 (coe v0) (coe v7) (coe v5))
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       ("L" :: Data.Text.Text)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (coe
                             du_showℕ_850
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_len_736 (coe v7)))
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (" = " :: Data.Text.Text)
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (d_showBody_1118 (coe v0) (coe v7) (coe v8) (coe v5) (coe v6))
                                ("\n" :: Data.Text.Text)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
