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

module MAlonzo.Code.Once.LinCore.ShowCore where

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
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.CoreOpt
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.ShowCore._._∋[_]_
d__'8715''91'_'93'__10 a0 a1 a2 a3 = ()
-- Once.LinCore.ShowCore._.Body
d_Body_32 a0 a1 a2 = ()
-- Once.LinCore.ShowCore._.Defs
d_Defs_42 a0 a1 = ()
-- Once.LinCore.ShowCore._.LF
d_LF_68 a0 = ()
-- Once.LinCore.ShowCore._.LTy
d_LTy_74 a0 = ()
-- Once.LinCore.ShowCore._.Sig
d_Sig_100 a0 = ()
-- Once.LinCore.ShowCore._.Tm
d_Tm_104 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.ShowCore._.Sig.info
d_info_672 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_672 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)
-- Once.LinCore.ShowCore._.Sig.sA
d_sA_674 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_674 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v0)
-- Once.LinCore.ShowCore._.Sig.sB
d_sB_676 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_676 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v0)
-- Once.LinCore.ShowCore._.SV
d_SV_764 a0 = ()
-- Once.LinCore.ShowCore.showℕ
d_showℕ_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showℕ_802 ~v0 = du_showℕ_802
du_showℕ_802 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showℕ_802 = coe MAlonzo.Code.Data.Nat.Show.d_show_56
-- Once.LinCore.ShowCore.nameS
d_nameS_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameS_804 ~v0 v1 = du_nameS_804 v1
du_nameS_804 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_nameS_804 v0
  = coe
      MAlonzo.Code.Data.String.Base.d_intersperse_30
      ("." :: Data.Text.Text)
      (MAlonzo.Code.Once.Spec.Name.d_parts_10 (coe v0))
-- Once.LinCore.ShowCore.sigS
d_sigS_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_sigS_808 ~v0 v1 = du_sigS_808 v1
du_sigS_808 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_sigS_808 v0
  = coe
      du_nameS_804
      (coe
         MAlonzo.Code.Once.SigOp.Info.d_name_116
         (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)))
-- Once.LinCore.ShowCore.labS
d_labS_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T__'8715''91'_'93'__738 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_labS_818 ~v0 ~v1 v2 ~v3 ~v4 = du_labS_818 v2
du_labS_818 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_labS_818 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("L" :: Data.Text.Text) (coe du_showℕ_802 v0)
-- Once.LinCore.ShowCore.p1
d_p1_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_p1_822 ~v0 v1 v2 = du_p1_822 v1 v2
du_p1_822 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_p1_822 v0 v1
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
-- Once.LinCore.ShowCore.p2
d_p2_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_p2_828 ~v0 v1 v2 v3 = du_p2_828 v1 v2 v3
du_p2_828 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_p2_828 v0 v1 v2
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
-- Once.LinCore.ShowCore.showSV
d_showSV_836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.T_SV_1324 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showSV_836 ~v0 v1 = du_showSV_836 v1
du_showSV_836 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.T_SV_1324 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showSV_836 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'unit_1326
        -> coe ("()" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'pair_1328 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("<" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showSV_836 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("," :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_showSV_836 (coe v2)) (">" :: Data.Text.Text))))
      MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'inl_1330 v1
        -> coe
             du_p1_822 (coe ("inl" :: Data.Text.Text))
             (coe du_showSV_836 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'inr_1332 v1
        -> coe
             du_p1_822 (coe ("inr" :: Data.Text.Text))
             (coe du_showSV_836 (coe v1))
      MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'var_1334 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("v" :: Data.Text.Text) (coe du_showℕ_802 v1)
      MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'int_1336 v1
        -> coe MAlonzo.Code.Data.Integer.Show.d_show_6 (coe v1)
      MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'op_1338 v1 v2
        -> coe
             du_p1_822
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_sigS_808 (coe v1))
                (coe
                   du_addTag_858
                   (coe MAlonzo.Code.Once.LinCore.CoreOpt.du_isAdd_1528 (coe v1))))
             (coe du_showSV_836 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.ShowCore._.addTag
d_addTag_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.T_SV_1324 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_addTag_858 ~v0 ~v1 ~v2 v3 = du_addTag_858 v3
du_addTag_858 ::
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_addTag_858 v0
  = if coe v0
      then coe ("{+}" :: Data.Text.Text)
      else coe ("{not +}" :: Data.Text.Text)
-- Once.LinCore.ShowCore.showMSV
d_showMSV_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.T_SV_1324 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showMSV_860 ~v0 v1 = du_showMSV_860 v1
du_showMSV_860 ::
  Maybe MAlonzo.Code.Once.LinCore.CoreOpt.T_SV_1324 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showMSV_860 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe du_showSV_836 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe ("?" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.ShowCore.carrierS
d_carrierS_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_carrierS_864 ~v0 v1 = du_carrierS_864 v1
du_carrierS_864 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_carrierS_864 v0
  = let v1 = "other" :: Data.Text.Text in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.C_One_180
           -> coe ("1" :: Data.Text.Text)
         MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v2 v3
           -> coe
                du_p2_828 (coe ("*" :: Data.Text.Text))
                (coe du_carrierS_864 (coe v2)) (coe du_carrierS_864 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v2 v3
           -> coe
                du_p2_828 (coe ("+" :: Data.Text.Text))
                (coe du_carrierS_864 (coe v2)) (coe du_carrierS_864 (coe v3))
         MAlonzo.Code.Once.LinCore.Core.C_Bt_196 v2
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Flat.C_int_48
                  -> coe ("Int" :: Data.Text.Text)
                MAlonzo.Code.Once.LinCore.Flat.C_float_50
                  -> coe ("Float" :: Data.Text.Text)
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v1)
-- Once.LinCore.ShowCore.showLF
d_showLF_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showLF_874 ~v0 v1 = du_showLF_874 v1
du_showLF_874 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showLF_874 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_Idf_136
        -> coe ("Id" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_Kone_138
        -> coe ("1" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_Kzero_140
        -> coe ("0" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_Kb_142 v1
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Flat.C_int_48
               -> coe ("Int" :: Data.Text.Text)
             MAlonzo.Code.Once.LinCore.Flat.C_float_50
               -> coe ("Float" :: Data.Text.Text)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_Kμ_144 v1
        -> coe
             du_p1_822 (coe ("\956" :: Data.Text.Text))
             (coe du_showLF_874 (coe v1))
      MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 v1 v2
        -> coe
             du_p2_828 (coe ("+" :: Data.Text.Text))
             (coe du_showLF_874 (coe v1)) (coe du_showLF_874 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 v1 v2
        -> coe
             du_p2_828 (coe ("*" :: Data.Text.Text))
             (coe du_showLF_874 (coe v1)) (coe du_showLF_874 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.ShowCore.showTm
d_showTm_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showTm_894 ~v0 ~v1 v2 v3 v4 v5 = du_showTm_894 v2 v3 v4 v5
du_showTm_894 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_Tm_816 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showTm_894 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.C_lid_844
        -> coe ("id" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C__'8728'l__854 v5 v8 v9
        -> coe
             du_p2_828 (coe ("\8728" :: Data.Text.Text))
             (coe du_showTm_894 (coe v0) (coe v5) (coe v2) (coe v8))
             (coe du_showTm_894 (coe v0) (coe v1) (coe v5) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'l__866 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v13 v14
                      -> coe
                           du_p2_828 (coe ("\8855" :: Data.Text.Text))
                           (coe du_showTm_894 (coe v0) (coe v11) (coe v13) (coe v9))
                           (coe du_showTm_894 (coe v0) (coe v12) (coe v14) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_ρl_872
        -> coe ("\961" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_ρl'8315'_878
        -> coe ("\961\8315" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lul_884
        -> coe ("\955u" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lul'8315'_890
        -> coe ("\955u\8315" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lassoc_900
        -> coe ("assoc" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lassoc'8315'_910
        -> coe ("assoc\8315" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lswap_918
        -> coe ("swap" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_dup_924
        -> coe ("dup" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_drop_930
        -> coe ("drop" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_linl_938
        -> coe ("inl" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_linr_946
        -> coe ("inr" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lcase_956 v8 v9
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v10 v11
               -> coe
                    du_p2_828 (coe ("case" :: Data.Text.Text))
                    (coe du_showTm_894 (coe v0) (coe v10) (coe v2) (coe v8))
                    (coe du_showTm_894 (coe v0) (coe v11) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lzero_962
        -> coe ("zero" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_ldist_972
        -> coe ("dist" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lIn_978
        -> coe ("In" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lOutμ_984
        -> coe ("Out" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lcata_998 v4 v6 v9 v10
        -> case coe v9 of
             MAlonzo.Code.Once.LinCore.Core.C_owns_780
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("(cata " :: Data.Text.Text)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (coe du_showLF_874 (coe v4))
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (" \8594" :: Data.Text.Text)
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (coe du_carrierS_864 (coe v2))
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (" [nil: " :: Data.Text.Text)
                                (coe
                                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                   (coe
                                      du_showMSV_860
                                      (coe
                                         MAlonzo.Code.Once.LinCore.CoreOpt.du_sev_1354
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.du_algE_792 (coe v4)
                                            (coe v0) (coe v9))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.du_algF_808 (coe v4)
                                               (coe v9))
                                            (coe v2))
                                         (coe v2) (coe v10)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.du_envOf_1340
                                            (coe v0))
                                         (coe
                                            MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'inl_1330
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'unit_1326))))
                                   (coe
                                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                      (" cons: " :: Data.Text.Text)
                                      (coe
                                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                         (coe
                                            du_showMSV_860
                                            (coe
                                               MAlonzo.Code.Once.LinCore.CoreOpt.du_sev_1354
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.du_algE_792
                                                  (coe v4) (coe v0) (coe v9))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.du_algF_808
                                                     (coe v4) (coe v9))
                                                  (coe v2))
                                               (coe v2) (coe v10)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.du_envOf_1340
                                                  (coe v0))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'inr_1332
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'pair_1328
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'var_1334
                                                        (coe (0 :: Integer)))
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.C_sv'45'var_1334
                                                        (coe (1 :: Integer)))))))
                                         (coe
                                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                            ("] " :: Data.Text.Text)
                                            (coe
                                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                               (coe
                                                  du_showTm_894
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.du_algE_792
                                                     (coe v4) (coe v0) (coe v9))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.du_algF_808
                                                        (coe v4) (coe v9))
                                                     (coe v2))
                                                  (coe v2) (coe v10))
                                               (")" :: Data.Text.Text))))))))))
             MAlonzo.Code.Once.LinCore.Core.C_borrows_782
               -> coe
                    du_p1_822 (coe ("bcata" :: Data.Text.Text))
                    (coe
                       du_showTm_894
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_algE_792 (coe v4) (coe v6)
                          (coe MAlonzo.Code.Once.LinCore.Core.C_borrows_782))
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.du_algF_808 (coe v4)
                             (coe MAlonzo.Code.Once.LinCore.Core.C_borrows_782))
                          (coe v2))
                       (coe v2) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lclo_1016 v4 v5 v6 v7 v8 v9 v10 v12
        -> coe
             du_p1_822 (coe ("clo" :: Data.Text.Text))
             (coe du_labS_818 (coe v5))
      MAlonzo.Code.Once.LinCore.Core.C_lapp_1030 v5 v10
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
               -> case coe v11 of
                    MAlonzo.Code.Once.LinCore.Core.C_Ct_188 v13 v14
                      -> coe
                           du_p1_822 (coe ("app" :: Data.Text.Text))
                           (coe du_labS_818 (coe v13))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lend_1040 v8
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v11 v12
                      -> coe
                           du_p1_822 (coe ("lend" :: Data.Text.Text))
                           (coe
                              du_showTm_894
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v0) (coe v9))
                              (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_blift_1048 v7
        -> coe
             du_p1_822 (coe ("blift" :: Data.Text.Text))
             (coe
                du_showTm_894 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                (coe v1) (coe v2) (coe v7))
      MAlonzo.Code.Once.LinCore.Core.C_bfst_1058 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
               -> coe
                    du_p1_822 (coe ("bfst" :: Data.Text.Text))
                    (coe du_showTm_894 (coe v9) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bsnd_1068 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v9 v10
               -> coe
                    du_p1_822 (coe ("bsnd" :: Data.Text.Text))
                    (coe du_showTm_894 (coe v10) (coe v1) (coe v2) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bcaseE_1078 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v10 v11
               -> coe
                    du_p2_828 (coe ("bcaseE" :: Data.Text.Text))
                    (coe du_showTm_894 (coe v10) (coe v1) (coe v2) (coe v8))
                    (coe du_showTm_894 (coe v11) (coe v1) (coe v2) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bout_1086 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C_μt_194 v8
               -> coe
                    du_p1_822 (coe ("bout" :: Data.Text.Text))
                    (coe
                       du_showTm_894
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198 (coe v8) (coe v0))
                       (coe v1) (coe v2) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bcopy_1090
        -> coe ("bcopy" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_bapp_1102 v5 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C_Ct_188 v10 v11
               -> coe
                    du_p1_822 (coe ("bapp" :: Data.Text.Text))
                    (coe du_labS_818 (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_llam_1116 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v11 v12 v13 v14
               -> coe
                    du_p1_822 (coe ("lam" :: Data.Text.Text))
                    (coe
                       du_showTm_894 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v13))
                       (coe v14) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_llamω_1130 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v11 v12 v13 v14
               -> coe
                    du_p1_822 (coe ("lam\969" :: Data.Text.Text))
                    (coe du_showTm_894 (coe v1) (coe v13) (coe v14) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_lev_1140
        -> coe ("ev" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_bev_1148
        -> coe ("bev" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_llamω'7580'_1162 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v11 v12 v13 v14
               -> coe
                    du_p1_822 (coe ("lam\969\7580" :: Data.Text.Text))
                    (coe
                       du_showTm_894 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v1) (coe v13))
                       (coe v14) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_levω_1172
        -> coe ("ev\969" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lunf_1180
        -> coe ("unf" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lout_1186
        -> coe ("out" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lconst_1192 v6
        -> coe ("const" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C_lop_1198 v4
        -> coe
             du_p1_822 (coe ("op" :: Data.Text.Text)) (coe du_sigS_808 (coe v4))
      MAlonzo.Code.Once.LinCore.Core.C_liter_1208 v7 v8
        -> coe
             du_p1_822 (coe ("iter" :: Data.Text.Text))
             (coe
                du_showTm_894 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 (coe v2) (coe v1))
                (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.ShowCore.showBody
d_showBody_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Body_2522 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showBody_958 ~v0 ~v1 v2 v3 = du_showBody_958 v2 v3
du_showBody_958 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sg_704 ->
  MAlonzo.Code.Once.LinCore.Core.T_Body_2522 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showBody_958 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.C_b1_2536 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C_sg_726 v8 v9 v10 v11 v12
               -> coe
                    du_p1_822 (coe ("once" :: Data.Text.Text))
                    (coe
                       du_showTm_894 (coe MAlonzo.Code.Once.LinCore.Core.C_One_180)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 (coe v10) (coe v11))
                       (coe v12) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.C_bω_2548 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C_sg_726 v8 v9 v10 v11 v12
               -> coe
                    du_p1_822 (coe ("many" :: Data.Text.Text))
                    (coe du_showTm_894 (coe v10) (coe v11) (coe v12) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.ShowCore.showDefs
d_showDefs_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showDefs_966 ~v0 v1 v2 = du_showDefs_966 v1 v2
du_showDefs_966 ::
  MAlonzo.Code.Once.LinCore.Core.T_Cx_728 ->
  MAlonzo.Code.Once.LinCore.Core.T_Defs_2550 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showDefs_966 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Core.C_ε_2552
        -> coe ("" :: Data.Text.Text)
      MAlonzo.Code.Once.LinCore.Core.C__'9656'__2558 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'9656'__732 v6 v7
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    (coe du_showDefs_966 (coe v6) (coe v4))
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       ("L" :: Data.Text.Text)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (coe
                             du_showℕ_802
                             (coe MAlonzo.Code.Once.LinCore.Core.du_len_734 (coe v6)))
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (" = " :: Data.Text.Text)
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                (coe du_showBody_958 (coe v7) (coe v5))
                                ("\n" :: Data.Text.Text)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
